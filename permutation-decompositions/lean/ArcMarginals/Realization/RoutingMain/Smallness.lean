module

public import ArcMarginals.Realization.RoutingMain.General
public import ArcMarginals.Realization.Network.Walk

@[expose] public section

/-!
# The smallness hypotheses of the routing lemma, from dispersion and local counting
-/

set_option linter.unusedSectionVars false

namespace Realization.RoutingMain

open Finset ArcMarginals Toolbox Toolbox.Skel Toolbox.Paths Realization.Network
open Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ]
  {U : κ → ι → ι → ℝ} {tr : κ → κ}

/-- Product of the matrices of a word, applied to a function. -/
def op (U : κ → ι → ι → ℝ) : List κ → (ι → ℝ) → ι → ℝ
  | [], f => f
  | k :: l, f => fun x => ∑ y, U k x y * op U l f y

lemma op_append (l l' : List κ) (f : ι → ℝ) : op U (l ++ l') f = op U l (op U l' f) := by
  induction l with
  | nil => rfl
  | cons k l ih => simp only [List.cons_append, op, ih]

lemma iter_op (k : κ) (f : ι → ℝ) : ∀ τ, iterP (U k) τ f = op U (List.replicate τ k) f
  | 0 => rfl
  | τ + 1 => by
    funext x
    show ∑ y, U k x y * iterP (U k) τ f y = ∑ y, U k x y * op U (List.replicate τ k) f y
    rw [iter_op k f τ]

variable (hU : Mats U tr)
include hU

lemma op_nonneg {f : ι → ℝ} (hf : ∀ x, 0 ≤ f x) : ∀ (l : List κ) x, 0 ≤ op U l f x
  | [], x => hf x
  | k :: l, _ => sum_nonneg fun y _ => mul_nonneg (hU.nonneg _ _ _) (op_nonneg hf l y)

lemma op_le {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x, f x ≤ c) : ∀ (l : List κ) x, op U l f x ≤ c
  | [], x => hf x
  | k :: l, x => by
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (op_le hc hf l y) (hU.nonneg k x y)).trans ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left hc (hU.row k x)

lemma op_ind (A : Finset ι) (l : List κ) (x : ι) : op U l (indS A) x = ∑ a ∈ A, op U l (indS {a}) x := by
  induction l generalizing x with
  | nil => simp [op, indS, sum_ite_eq]
  | cons k l ih =>
    show ∑ y, U k x y * op U l (indS A) y = ∑ a ∈ A, ∑ y, U k x y * op U l (indS {a}) y
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [ih y, mul_sum]

/-- A word moves along walks of `Γ` of at most its length. -/
lemma op_reach {Γ : SimpleGraph ι} (supp : ∀ k x y, U k x y ≠ 0 → x = y ∨ Γ.Adj x y) (z : ι) :
    ∀ (l : List κ) (x : ι), op U l (indS {z}) x ≠ 0 → ∃ w : Γ.Walk x z, w.length ≤ l.length
  | [], x, h => by
    change indS {z} x ≠ 0 at h
    unfold indS at h
    split_ifs at h with c
    · rw [mem_singleton] at c
      subst c
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · exact absurd rfl h
  | k :: l, x, h => by
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨w, hw⟩ := op_reach supp z l y (right_ne_zero_of_mul hy)
    rcases supp k x y (left_ne_zero_of_mul hy) with e | adj
    · subst e; exact ⟨w, hw.trans (Nat.le_succ _)⟩
    · exact ⟨SimpleGraph.Walk.cons adj w, by simpa using hw⟩

/-- **Entries of mixed products.** -/
lemma op_entry {m J : ℕ} {b : ℝ} (hm : 1 ≤ m) (hcol : ∀ k y, (univ.filter fun x => U k x y ≠ 0).card ≤ m)
    (hb : 0 ≤ b) (norm : ∀ k, ∀ S T : Finset ι, S.card ≤ m ^ J → T.card ≤ m ^ J → LocalNormLE (U k) S T b)
    (a u : ι) (l : List κ) (hl : l.length ≤ J) : op U l (indS {a}) u ≤ b ^ l.length := by
  set S : List κ → Finset ι := fun l => univ.filter fun u => op U l (indS {a}) u ≠ 0 with hS
  have card : ∀ l : List κ, (S l).card ≤ m ^ l.length := by
    intro l
    induction l with
    | nil =>
      refine le_trans (card_le_card (t := {a}) fun u hu => ?_) (by simp)
      have h := (mem_filter.1 hu).2
      change indS {a} u ≠ 0 at h
      unfold indS at h
      split_ifs at h with c
      · exact c
      · exact absurd rfl h
    | cons k l ih =>
      have sub : S (k :: l) ⊆ (S l).biUnion fun y => univ.filter fun x => U k x y ≠ 0 := by
        intro u hu
        obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 hu).2
        exact mem_biUnion.2 ⟨y, mem_filter.2 ⟨mem_univ _, right_ne_zero_of_mul hy⟩,
          mem_filter.2 ⟨mem_univ _, left_ne_zero_of_mul hy⟩⟩
      refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ m fun y _ => hcol k y).trans ?_)
      rw [List.length_cons, pow_succ]
      exact Nat.mul_le_mul_right m ih
  set Qf : List κ → ℝ := fun l => ∑ u ∈ S l, op U l (indS {a}) u ^ 2 with hQ
  have Q0 : ∀ l, 0 ≤ Qf l := fun l => sum_nonneg fun _ _ => sq_nonneg _
  have all : ∀ l : List κ, l.length ≤ J → Qf l ≤ (b ^ l.length) ^ 2 := by
    intro l
    induction l with
    | nil =>
      intro _
      have e : S [] ⊆ {a} := by
        intro u hu
        have h := (mem_filter.1 hu).2
        change indS {a} u ≠ 0 at h
        unfold indS at h
        split_ifs at h with c
        · exact c
        · exact absurd rfl h
      refine le_trans (sum_le_sum_of_subset_of_nonneg e fun _ _ _ => sq_nonneg _) ?_
      simp [op, indS]
    | cons k l ih =>
      intro hj
      have hj' : l.length + 1 ≤ J := by simpa using hj
      have step : Qf (k :: l) ≤ b ^ 2 * Qf l := by
        have c1 : (S (k :: l)).card ≤ m ^ J := (card _).trans (Nat.pow_le_pow_right hm hj)
        have c2 : (S l).card ≤ m ^ J := (card _).trans (Nat.pow_le_pow_right hm (by omega))
        have h := norm k (S (k :: l)) (S l) c1 c2 (op U (k :: l) (indS {a})) (op U l (indS {a}))
        have e : ∑ x ∈ S (k :: l), ∑ y ∈ S l, U k x y * op U (k :: l) (indS {a}) x * op U l (indS {a}) y =
            Qf (k :: l) := by
          refine sum_congr rfl fun x _ => ?_
          have r : op U (k :: l) (indS {a}) x = ∑ y ∈ S l, U k x y * op U l (indS {a}) y := by
            refine (sum_filter_of_ne (p := fun y => op U l (indS {a}) y ≠ 0) fun y _ hy => ?_).symm
            exact right_ne_zero_of_mul hy
          rw [sq]
          nth_rewrite 3 [r]
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
        rw [e] at h
        change Qf (k :: l) ^ 2 ≤ b ^ 2 * Qf (k :: l) * Qf l at h
        rcases (Q0 (k :: l)).eq_or_lt with z | z
        · rw [← z]; exact mul_nonneg (sq_nonneg _) (Q0 l)
        · refine le_of_mul_le_mul_left ?_ z
          calc Qf (k :: l) * Qf (k :: l) = Qf (k :: l) ^ 2 := (sq _).symm
            _ ≤ b ^ 2 * Qf (k :: l) * Qf l := h
            _ = Qf (k :: l) * (b ^ 2 * Qf l) := by ring
      refine step.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg _)).trans_eq ?_)
      rw [List.length_cons]; ring
  have le : op U l (indS {a}) u ^ 2 ≤ Qf l := by
    by_cases h : op U l (indS {a}) u = 0
    · rw [h]; simpa using Q0 l
    · exact single_le_sum (f := fun u => op U l (indS {a}) u ^ 2) (fun _ _ => sq_nonneg _)
        (mem_filter.2 ⟨mem_univ _, h⟩)
  have := le.trans (all l hl)
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq this (pow_nonneg hb _))

/-- At most `s` points of `A` within distance `r` of any point. -/
def LocalCount (Γ : SimpleGraph ι) (r : ℕ) (A : Finset ι) (s : ℕ) : Prop :=
  ∀ x, (A.filter fun z => ∃ w : Γ.Walk x z, w.length ≤ r).card ≤ s

/-- A word of length at most `J` on a set with local count `s` is at most `s` times the entries. -/
lemma op_set {Γ : SimpleGraph ι} (supp : ∀ k x y, U k x y ≠ 0 → x = y ∨ Γ.Adj x y) {J s : ℕ} {A : Finset ι}
    (hA : LocalCount Γ J A s) {c : ℝ} (hc : 0 ≤ c) (l : List κ) (hl : l.length ≤ J) (x : ι)
    (entry : ∀ z, op U l (indS {z}) x ≤ c) : op U l (indS A) x ≤ s * c := by
  rw [op_ind hU]
  have e : ∑ a ∈ A, op U l (indS {a}) x =
      ∑ a ∈ A.filter (fun z => ∃ w : Γ.Walk x z, w.length ≤ J), op U l (indS {a}) x := by
    refine (sum_filter_of_ne fun z _ h => ?_).symm
    obtain ⟨w, hw⟩ := op_reach hU supp z l x h
    exact ⟨w, hw.trans hl⟩
  rw [e]
  refine (sum_le_card_nsmul _ _ c fun z _ => entry z).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hA x)) hc

/-- **The smallness hypotheses of `routing`.** -/
theorem smallness_of {Γ : SimpleGraph ι} (supp : ∀ k x y, U k x y ≠ 0 → x = y ∨ Γ.Adj x y)
    {m J s sB bb : ℕ} {b : ℝ} (hm : 1 ≤ m) (hJ : 1 ≤ J) (hcol : ∀ k y, (univ.filter fun x => U k x y ≠ 0).card ≤ m)
    (hb : 0 ≤ b) (norm : ∀ k, ∀ S T : Finset ι, S.card ≤ m ^ J → T.card ≤ m ^ J → LocalNormLE (U k) S T b)
    {S BS : Finset ι} {N : ι → ι → Prop} (symm : ∀ x y, N x y → N y x)
    (card : ∀ z, (univ.filter fun w => N z w).card ≤ bb)
    (hS : LocalCount Γ J S s) (hBS : LocalCount Γ J BS sB) :
    Smallness U S BS N J bb (s * b) (((s + sB + bb : ℕ) : ℝ) * b ^ J) := by
  have entry1 : ∀ (l : List κ), 1 ≤ l.length → ∀ x z, op U l (indS {z}) x ≤ b := by
    intro l hl x z
    obtain ⟨l', k, rfl⟩ : ∃ l' k, l = l' ++ [k] :=
      ⟨l.dropLast, l.getLast (fun h => by simp [h] at hl), (List.dropLast_append_getLast _).symm⟩
    rw [op_append]
    refine op_le hU hb (fun w => ?_) l' x
    have h := op_entry hU hm hcol hb norm z w [k] (by simpa using hJ)
    simpa using h
  -- words of length at least `J`
  have long : ∀ (A : Finset ι) (c : ℕ), LocalCount Γ J A c → c ≤ s + sB + bb → ∀ (l : List κ), J ≤ l.length →
      ∀ x, op U l (indS A) x ≤ ((s + sB + bb : ℕ) : ℝ) * b ^ J := by
    intro A c hA hc l hl x
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc) (pow_nonneg hb J))
    rw [← List.take_append_drop (l.length - J) l, op_append]
    have len : (l.drop (l.length - J)).length = J := by rw [List.length_drop]; omega
    refine op_le hU (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb _)) (fun w => ?_) _ x
    refine op_set hU supp hA (pow_nonneg hb _) _ len.le w fun z => ?_
    have h := op_entry hU hm hcol hb norm z w _ len.le
    rwa [len] at h
  have two : ∀ (k k' : κ) (τ τ' : ℕ), iterP (U k) τ (iterP (U k') τ' (indS S)) =
      op U (List.replicate τ k ++ List.replicate τ' k') (indS S) := fun k k' τ τ' => by
    rw [op_append, ← iter_op, ← iter_op]
  refine
    { ε_nonneg := mul_nonneg (Nat.cast_nonneg _) hb
      β_nonneg := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb _)
      symm := symm
      one := fun k k' τ τ' x h1 h2 => ?_
      far := fun k k' τ τ' x h => ?_
      ball := fun k τ x h => ?_
      back := fun k τ x h => ?_
      card := card }
  · rw [two]
    have len : (List.replicate τ k ++ List.replicate τ' k').length = τ + τ' := by simp
    refine op_set hU supp hS hb _ (by omega) x fun z => ?_
    exact entry1 _ (by omega) x z
  · rw [two]
    exact long S s hS (by omega) _ (by simpa using h) x
  · rw [iter_op]
    exact long BS sB hBS (by omega) _ (by simpa using h) x
  · rw [iter_op]
    have e : (fun w => if N x w then (1 : ℝ) else 0) = indS (univ.filter fun w => N x w) := by
      funext w; simp [indS]
    rw [e]
    refine long _ bb (fun y => ?_) (by omega) _ (by simpa using h) _
    exact (card_filter_le _ _).trans (card x)

end Realization.RoutingMain
