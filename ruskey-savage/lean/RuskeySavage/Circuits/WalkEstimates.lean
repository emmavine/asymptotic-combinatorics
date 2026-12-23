module

public import RuskeySavage.Circuits.Determinants
public import RuskeySavage.Tools.DispersionOfProducts

@[expose] public section

/-!
# Walk estimates for the circuit theorem: mixing, dispersion, exceptional rows, balls
-/

set_option linter.unusedSectionVars false

namespace Combined.Circuits

open Finset Matrix SimpleGraph RuskeySavage Combined.Proofs

variable {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}

/-- Doubly stochastic matrices. -/
structure Dbl (A : Matrix α α ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ A x y
  row : ∀ x, ∑ y, A x y = 1
  col : ∀ y, ∑ x, A x y = 1

lemma Dbl.sub (h : Dbl A) : Sub A := ⟨h.nonneg, fun x => (h.row x).le⟩

lemma Dbl.transpose (h : Dbl A) : Dbl Aᵀ := ⟨fun x y => h.nonneg y x, h.col, h.row⟩

/-- Jensen: a doubly stochastic matrix does not increase the Euclidean norm. -/
lemma Dbl.sq_le (h : Dbl A) (f : α → ℝ) : ∑ x, (∑ y, A x y * f y) ^ 2 ≤ ∑ y, f y ^ 2 := by
  refine (sum_le_sum fun x _ => pstep_sq_le (P := fun a b => A a b) h.nonneg
    (fun u => (h.row u).le) f x).trans_eq ?_
  simp only [pstep]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← sum_mul, h.col, one_mul]

lemma Dbl.pow (h : Dbl A) (n : ℕ) : Dbl (A ^ n) := by
  have key : ∀ (B : Matrix α α ℝ), Dbl B → ∀ x, ∑ y, (B ^ n) x y = 1 := by
    intro B hB
    induction n with
    | zero => intro x; simp [Matrix.one_apply]
    | succ n ih =>
      intro x
      simp only [pow_succ_apply]
      rw [sum_comm]
      simp only [← mul_sum, ih, mul_one, hB.row]
  refine ⟨pow_nonneg' h.nonneg n, key A h, fun y => ?_⟩
  have := key Aᵀ h.transpose y
  simpa [← Matrix.transpose_pow] using this

/-! ## Mixing -/

/-- A contraction on centered vectors gives near-uniform entries. -/
lemma mixing (h : Dbl A) {γ : ℝ} (hγ1 : γ ≤ 1)
    (hc : ∀ f : α → ℝ, ∑ y, f y = 0 → ∑ x, (∑ y, A x y * f y) ^ 2 ≤ (1 - γ) * ∑ y, f y ^ 2)
    (t : ℕ) (x y : α) : ((A ^ t) x y - (Fintype.card α : ℝ)⁻¹) ^ 2 ≤ (1 - γ) ^ t := by
  set m : ℝ := (Fintype.card α : ℝ) with hm
  have hm0 : 0 < m := by
    have : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨x⟩
    rw [hm]; exact_mod_cast this
  have hg : 0 ≤ 1 - γ := by linarith
  set f : α → ℝ := fun z => (if z = y then 1 else 0) - m⁻¹ with hf
  have hf0 : ∑ z, f z = 0 := by
    simp only [hf, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
      nsmul_eq_mul, ← hm]
    field_simp
    ring
  have hf1 : ∑ z, f z ^ 2 ≤ 1 := by
    have : ∑ z, f z ^ 2 = 1 - m⁻¹ := by
      have e : ∀ z, f z ^ 2 = (if z = y then 1 - 2 * m⁻¹ else 0) + m⁻¹ ^ 2 := fun z => by
        simp only [hf]; split_ifs <;> ring
      simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
        nsmul_eq_mul, ← hm]
      field_simp
      ring
    rw [this]
    have : 0 ≤ m⁻¹ := by positivity
    linarith
  set g : ℕ → α → ℝ := fun k z => ∑ w, (A ^ k) z w * f w with hgdef
  have hstep : ∀ k z, g (k + 1) z = ∑ w, A z w * g k w := by
    intro k z
    simp only [hgdef, pow_succ_apply, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have hsum : ∀ k, ∑ z, g k z = 0 := by
    intro k
    simp only [hgdef]
    rw [sum_comm]
    simp only [← sum_mul, (h.pow k).col, one_mul, hf0]
  have hnorm : ∀ k, ∑ z, g k z ^ 2 ≤ (1 - γ) ^ k := by
    intro k
    induction k with
    | zero => simpa [hgdef, Matrix.one_apply] using hf1
    | succ k ih =>
      simp only [hstep]
      refine (hc (g k) (hsum k)).trans ?_
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih hg
  have hgx : g t x = (A ^ t) x y - m⁻¹ := by
    simp only [hgdef, hf, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, if_true, ← sum_mul, (h.pow t).row, one_mul]
  rw [← hgx]
  exact (single_le_sum (f := fun z => g t z ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)).trans
    (hnorm t)

lemma seqP_const (A : Matrix α α ℝ) (m : ℕ) (u v : α) :
    seqP (fun _ a b => A a b) m (fun w => if w = v then 1 else 0) u = (A ^ m) u v := by
  induction m generalizing u with
  | zero => simp [seqP, Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ_apply]
    exact sum_congr rfl fun w _ => by rw [ih]

/-! ## Balls of the graph of common columns -/

variable (nbr : α → Finset α)

def ball : ℕ → Finset α → Finset α
  | 0, X => X
  | k + 1, X => ball k X ∪ (ball k X).biUnion nbr

lemma ball_mono_k (X : Finset α) {k l : ℕ} (h : k ≤ l) : ball nbr k X ⊆ ball nbr l X := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

lemma card_ball (X : Finset α) {Δ : ℕ} (hΔ : ∀ u, (nbr u).card ≤ Δ) (k : ℕ) :
    (ball nbr k X).card ≤ X.card * (1 + Δ) ^ k := by
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    have h1 : ((ball nbr k X).biUnion nbr).card ≤ (ball nbr k X).card * Δ :=
      card_biUnion_le.trans ((sum_le_sum fun u _ => hΔ u).trans_eq (by rw [sum_const, smul_eq_mul]))
    calc (ball nbr (k + 1) X).card ≤ (ball nbr k X).card + ((ball nbr k X).biUnion nbr).card :=
          card_union_le _ _
      _ ≤ (ball nbr k X).card * (1 + Δ) := by rw [mul_add, mul_one]; omega
      _ ≤ X.card * (1 + Δ) ^ k * (1 + Δ) := Nat.mul_le_mul_right _ ih
      _ = X.card * (1 + Δ) ^ (k + 1) := by rw [pow_succ, mul_assoc]

lemma mem_ball_succ {X : Finset α} {k : ℕ} {v : α} :
    v ∈ ball nbr (k + 1) X ↔ v ∈ ball nbr k X ∨ ∃ w ∈ ball nbr k X, v ∈ nbr w := by
  simp [ball]

lemma exists_ball {X : Finset α} {k : ℕ} {v : α} (hv : v ∈ ball nbr k X) :
    ∃ u ∈ X, v ∈ ball nbr k {u} := by
  induction k generalizing v with
  | zero => exact ⟨v, hv, mem_singleton_self _⟩
  | succ k ih =>
    rcases (mem_ball_succ nbr).1 hv with h | ⟨w, hw, hvw⟩
    · obtain ⟨u, hu, h'⟩ := ih h
      exact ⟨u, hu, (mem_ball_succ nbr).2 (Or.inl h')⟩
    · obtain ⟨u, hu, h'⟩ := ih hw
      exact ⟨u, hu, (mem_ball_succ nbr).2 (Or.inr ⟨w, h', hvw⟩)⟩

lemma ball_nbr_subset {u w : α} (h : w ∈ nbr u) (k : ℕ) :
    ball nbr k {w} ⊆ ball nbr (k + 1) {u} := by
  induction k with
  | zero =>
    intro v hv
    obtain rfl : v = w := mem_singleton.1 hv
    exact (mem_ball_succ nbr).2 (Or.inr ⟨u, mem_singleton_self _, h⟩)
  | succ k ih =>
    intro v hv
    rcases (mem_ball_succ nbr).1 hv with h' | ⟨x, hx, hvx⟩
    · exact (mem_ball_succ nbr).2 (Or.inl (ih h'))
    · exact (mem_ball_succ nbr).2 (Or.inr ⟨x, ih hx, hvx⟩)

lemma ball_symm (hs : ∀ u v, v ∈ nbr u → u ∈ nbr v) {k : ℕ} {u v : α} (h : v ∈ ball nbr k {u}) :
    u ∈ ball nbr k {v} := by
  induction k generalizing v with
  | zero => simp [ball] at h ⊢; exact h.symm
  | succ k ih =>
    rcases (mem_ball_succ nbr).1 h with h' | ⟨w, hw, hvw⟩
    · exact (mem_ball_succ nbr).2 (Or.inl (ih h'))
    · exact ball_nbr_subset nbr (hs _ _ hvw) k (ih hw)

/-- A walk starting far from `C` never meets `C`. -/
lemma pow_far {X : Matrix α α ℝ} (hX : ∀ u v, X u v ≠ 0 → v ∈ nbr u)
    (hs : ∀ u v, v ∈ nbr u → u ∈ nbr v) (C : Finset α) (i : ℕ) (x : α) (hx : x ∉ ball nbr i C)
    (y : α) : (X ^ i) x y = (res X Cᶜ ^ i) x y := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ_apply, pow_succ_apply]
    refine sum_congr rfl fun w _ => ?_
    have hxC : x ∉ C := fun h => hx (ball_mono_k nbr C (Nat.zero_le _) h)
    by_cases h0 : X x w = 0
    · rw [res_apply, h0, ite_self, zero_mul, zero_mul]
    · have hw : w ∉ ball nbr i C := fun h =>
        hx ((mem_ball_succ nbr).2 (Or.inr ⟨w, h, hs _ _ (hX _ _ h0)⟩))
      have hwC : w ∉ C := fun h => hw (ball_mono_k nbr C (Nat.zero_le _) h)
      rw [res_apply, if_pos ⟨mem_compl.2 hxC, mem_compl.2 hwC⟩, ih w hw]

/-- Two matrices that agree near `C` have the same walks near `C`. -/
lemma pow_near {X Y : Matrix α α ℝ} (hX : ∀ u v, X u v ≠ 0 → v ∈ nbr u)
    (hY : ∀ u v, Y u v ≠ 0 → v ∈ nbr u) (C : Finset α) (R : ℕ)
    (hXY : ∀ u v, v ∈ ball nbr R C → X u v = Y u v) (i k : ℕ) (hk : k + i ≤ R) (x : α)
    (hx : x ∈ ball nbr k C) (y : α) : (X ^ i) x y = (Y ^ i) x y := by
  induction i generalizing x k with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ_apply, pow_succ_apply]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ nbr x
    · have hw' : w ∈ ball nbr (k + 1) C := (mem_ball_succ nbr).2 (Or.inr ⟨x, hx, hw⟩)
      rw [hXY x w (ball_mono_k nbr C (by omega) hw'), ih (k + 1) (by omega) w hw']
    · have h1 : X x w = 0 := by
        by_contra h; exact hw (hX _ _ h)
      have h2 : Y x w = 0 := by
        by_contra h; exact hw (hY _ _ h)
      rw [h1, h2, zero_mul, zero_mul]

lemma trace_local {X Y : Matrix α α ℝ} (hX : ∀ u v, X u v ≠ 0 → v ∈ nbr u)
    (hY : ∀ u v, Y u v ≠ 0 → v ∈ nbr u) (hs : ∀ u v, v ∈ nbr u → u ∈ nbr v) (C : Finset α)
    (J : ℕ) (hXY : ∀ u v, v ∈ ball nbr (2 * J) C → X u v = Y u v) (i : ℕ) (hi : i ≤ J) :
    (X ^ i).trace - (res X Cᶜ ^ i).trace = (Y ^ i).trace - (res Y Cᶜ ^ i).trace := by
  have hr : ∀ (Z : Matrix α α ℝ), (∀ u v, Z u v ≠ 0 → v ∈ nbr u) →
      ∀ u v, res Z Cᶜ u v ≠ 0 → v ∈ nbr u := by
    intro Z hZ u v h
    refine hZ u v fun h0 => h ?_
    rw [res_apply, h0, ite_self]
  simp only [Matrix.trace, Matrix.diag_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ ball nbr J C
  · rw [pow_near nbr hX hY C (2 * J) hXY i J (by omega) x hx x,
      pow_near nbr (hr X hX) (hr Y hY) C (2 * J) (fun u v hv => by
        simp only [res_apply, hXY u v hv]) i J (by omega) x hx x]
  · have hx' : x ∉ ball nbr i C := fun h => hx (ball_mono_k nbr C hi h)
    rw [← pow_far nbr hX hs C i x hx' x, ← pow_far nbr hY hs C i x hx' x, sub_self, sub_self]

/-! ## Exceptional rows -/

/-- The greedy construction of the exceptional set. -/
lemma exists_exceptional (Q : α → α → ℝ) (hQ : ∀ u v, 0 ≤ Q u v) (S : Finset α) {ξ ε : ℝ}
    (hξ : 0 ≤ ξ) (hε0 : 0 ≤ ε) (hε : ε < 1)
    (hb : ∀ E : Finset α, E.card ≤ S.card → (∀ u ∈ E, ξ < ∑ v ∈ S ∪ E, Q u v) →
      (E.card : ℝ) ≤ ε * S.card) :
    ∃ E : Finset α, (E.card : ℝ) ≤ ε * S.card ∧ ∀ u ∉ E, ∑ v ∈ S ∪ E, Q u v ≤ ξ := by
  classical
  set F := univ.powerset.filter fun E : Finset α =>
    E.card ≤ S.card ∧ ∀ u ∈ E, ξ < ∑ v ∈ S ∪ E, Q u v with hF
  have hne : F.Nonempty := ⟨∅, by simp [hF]⟩
  obtain ⟨E, hE, hmax⟩ := F.exists_max_image card hne
  obtain ⟨-, hEc, hEq⟩ := mem_filter.1 hE
  have hEe := hb E hEc hEq
  refine ⟨E, hEe, fun u hu => ?_⟩
  by_contra hc
  rw [not_le] at hc
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    have : E.card = 0 := by simpa using hEc
    rw [card_eq_zero] at this
    subst this
    simp at hc
    linarith
  have hlt : E.card < S.card := by
    have h1 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have h2 : ε * S.card < 1 * S.card := mul_lt_mul_of_pos_right hε h1
    have : (E.card : ℝ) < S.card := by linarith
    exact_mod_cast this
  have hmono : ∀ w, ∑ v ∈ S ∪ E, Q w v ≤ ∑ v ∈ S ∪ insert u E, Q w v := fun w =>
    sum_le_sum_of_subset_of_nonneg (union_subset_union_right (subset_insert _ _))
      fun v _ _ => hQ w v
  have hmem : insert u E ∈ F := by
    refine mem_filter.2 ⟨mem_powerset.2 (subset_univ _), ?_, fun w hw => ?_⟩
    · rw [card_insert_of_notMem hu]; omega
    · rcases mem_insert.1 hw with rfl | hw
      · exact hc.trans_le (hmono _)
      · exact (hEq w hw).trans_le (hmono _)
  have := hmax _ hmem
  rw [card_insert_of_notMem hu] at this
  omega

end Combined.Circuits
