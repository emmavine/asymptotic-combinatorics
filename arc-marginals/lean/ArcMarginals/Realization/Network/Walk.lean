module

public import ArcMarginals.Realization.System.Reduction

@[expose] public section

/-!
# Walk lemmas for the access estimates
-/

set_option linter.unusedSectionVars false

namespace Realization.Network

open Finset Toolbox

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Indicator of a set. -/
def ind (S : Finset ι) (x : ι) : ℝ := if x ∈ S then 1 else 0

lemma ind_nonneg (S : Finset ι) (x : ι) : 0 ≤ ind S x := by
  unfold ind; split_ifs; exacts [zero_le_one, le_rfl]

/-- Nonnegative matrix with all row sums one. -/
structure Stoch (P : ι → ι → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ P x y
  row : ∀ x, ∑ y, P x y = 1

variable {P : ι → ι → ℝ}

lemma iter_nonneg (h : ∀ x y, 0 ≤ P x y) {f : ι → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ j x, 0 ≤ iterP P j f x
  | 0, x => hf x
  | j + 1, _ => sum_nonneg fun y _ => mul_nonneg (h _ _) (iter_nonneg h hf j y)

lemma iter_le (h : Stoch P) {f : ι → ℝ} {b : ℝ} (hf : ∀ x, f x ≤ b) : ∀ j x, iterP P j f x ≤ b
  | 0, x => hf x
  | j + 1, x => by
    calc iterP P (j + 1) f x = ∑ y, P x y * iterP P j f y := rfl
      _ ≤ ∑ y, P x y * b := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (iter_le h hf j y) (h.nonneg _ _)
      _ = b := by rw [← sum_mul, h.row, one_mul]

lemma iter_add (f : ι → ℝ) (i : ℕ) : ∀ j x, iterP P (j + i) f x = iterP P j (iterP P i f) x
  | 0, x => by rw [Nat.zero_add]; rfl
  | j + 1, x => by
    rw [Nat.succ_add]
    exact sum_congr rfl fun y _ => by rw [iter_add f i j y]

lemma iter_sum {κ : Type*} (s : Finset κ) (g : κ → ι → ℝ) :
    ∀ j x, iterP P j (fun y => ∑ k ∈ s, g k y) x = ∑ k ∈ s, iterP P j (g k) x
  | 0, _ => rfl
  | j + 1, x => by
    change ∑ y, P x y * iterP P j (fun y => ∑ k ∈ s, g k y) y = ∑ k ∈ s, ∑ y, P x y * iterP P j (g k) y
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [iter_sum s g j y, mul_sum]

lemma iter_ind (A : Finset ι) (j : ℕ) (x : ι) :
    iterP P j (ind A) x = ∑ a ∈ A, iterP P j (ind {a}) x := by
  have e : ind A = fun y => ∑ a ∈ A, ind {a} y := by
    funext y
    simp [ind, sum_ite_eq]
  rw [e, iter_sum]

/-- The points from which `a` is reached in exactly `j` steps are at most `m^j`, `m` a bound for the columns. -/
lemma card_back {m : ℕ} (hcol : ∀ y, (univ.filter fun x => P x y ≠ 0).card ≤ m) (a : ι) :
    ∀ j : ℕ, (univ.filter fun u => iterP P j (ind {a}) u ≠ 0).card ≤ m ^ j
  | 0 => by
    refine le_trans (card_le_card (t := {a}) fun u hu => ?_) (by simp)
    have h := (mem_filter.1 hu).2
    change ind {a} u ≠ 0 at h
    unfold ind at h
    split_ifs at h with c
    · exact c
    · exact absurd rfl h
  | j + 1 => by
    set S := univ.filter fun u => iterP P j (ind {a}) u ≠ 0 with hS
    have sub : (univ.filter fun u => iterP P (j + 1) (ind {a}) u ≠ 0) ⊆
        S.biUnion fun y => univ.filter fun x => P x y ≠ 0 := by
      intro u hu
      obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 hu).2
      exact mem_biUnion.2 ⟨y, mem_filter.2 ⟨mem_univ _, right_ne_zero_of_mul hy⟩,
        mem_filter.2 ⟨mem_univ _, left_ne_zero_of_mul hy⟩⟩
    refine le_trans (card_le_card sub) (le_trans (card_biUnion_le_card_mul _ _ m fun y _ => hcol y) ?_)
    rw [pow_succ]
    exact Nat.mul_le_mul_right m (card_back hcol a j)

/-- **Entries of powers.** If the local norm of `P` is at most `b` on sets of at most `m^J` points, then the
entries of `P^J` are at most `b^J`. -/
lemma entry_pow {m J : ℕ} {b : ℝ} (hm : 1 ≤ m) (hcol : ∀ y, (univ.filter fun x => P x y ≠ 0).card ≤ m)
    (hb : 0 ≤ b) (norm : ∀ S T : Finset ι, S.card ≤ m ^ J → T.card ≤ m ^ J → LocalNormLE P S T b)
    (a u : ι) : iterP P J (ind {a}) u ≤ b ^ J := by
  set F : ℕ → ι → ℝ := fun j => iterP P j (ind {a}) with hF
  set S : ℕ → Finset ι := fun j => univ.filter fun u => F j u ≠ 0 with hS
  set Q : ℕ → ℝ := fun j => ∑ u ∈ S j, F j u ^ 2 with hQ
  have Q0 : ∀ j, 0 ≤ Q j := fun j => sum_nonneg fun _ _ => sq_nonneg _
  have card : ∀ j ≤ J, (S j).card ≤ m ^ J := fun j hj =>
    (card_back hcol a j).trans (Nat.pow_le_pow_right hm hj)
  have step : ∀ j, j + 1 ≤ J → Q (j + 1) ≤ b ^ 2 * Q j := by
    intro j hj
    have h := norm (S (j + 1)) (S j) (card _ hj) (card j (by omega)) (F (j + 1)) (F j)
    have e : ∑ x ∈ S (j + 1), ∑ y ∈ S j, P x y * F (j + 1) x * F j y = Q (j + 1) := by
      refine sum_congr rfl fun x _ => ?_
      have r : F (j + 1) x = ∑ y ∈ S j, P x y * F j y := by
        refine (sum_filter_of_ne (p := fun y => F j y ≠ 0) fun y _ hy => ?_).symm
        exact right_ne_zero_of_mul hy
      rw [sq]
      nth_rewrite 3 [r]
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [e] at h
    change Q (j + 1) ^ 2 ≤ b ^ 2 * Q (j + 1) * Q j at h
    rcases (Q0 (j + 1)).eq_or_lt with z | z
    · rw [← z]; exact mul_nonneg (sq_nonneg _) (Q0 j)
    · refine le_of_mul_le_mul_left ?_ z
      calc Q (j + 1) * Q (j + 1) = Q (j + 1) ^ 2 := (sq _).symm
        _ ≤ b ^ 2 * Q (j + 1) * Q j := h
        _ = Q (j + 1) * (b ^ 2 * Q j) := by ring
  have base : Q 0 ≤ 1 := by
    have e : S 0 ⊆ {a} := by
      intro u hu
      have h := (mem_filter.1 hu).2
      change ind {a} u ≠ 0 at h
      unfold ind at h
      split_ifs at h with c
      · exact c
      · exact absurd rfl h
    refine le_trans (sum_le_sum_of_subset_of_nonneg e fun _ _ _ => sq_nonneg _) ?_
    rw [sum_singleton]
    change ind {a} a ^ 2 ≤ 1
    simp [ind]
  have all : ∀ j ≤ J, Q j ≤ (b ^ j) ^ 2 := by
    intro j
    induction j with
    | zero => intro _; simpa using base
    | succ j ih =>
      intro hj
      refine (step j hj).trans ((mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg _)).trans_eq ?_)
      ring
  have le : F J u ^ 2 ≤ Q J := by
    by_cases h : F J u = 0
    · rw [h]; simpa using Q0 J
    · exact single_le_sum (f := fun u => F J u ^ 2) (fun _ _ => sq_nonneg _)
        (mem_filter.2 ⟨mem_univ _, h⟩)
  have := le.trans (all J le_rfl)
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq this (pow_nonneg hb J))

end Realization.Network
