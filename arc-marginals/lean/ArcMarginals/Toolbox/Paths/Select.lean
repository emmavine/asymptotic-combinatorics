module

public import ArcMarginals.Toolbox.Choice.SmallSums

@[expose] public section

/-!
# Choosing walks: local lemma, and masses after conditioning
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Toolbox.Paths

open Finset ArcMarginals Toolbox Toolbox.Proofs
open Classical

/-- `1 - ∑ x ≤ ∏ (1 - x)`. -/
lemma one_sub_sum_le {T : Type} (S : Finset T) (x : T → ℝ) (h0 : ∀ e, 0 ≤ x e) (h1 : ∀ e, x e ≤ 1) :
    1 - ∑ e ∈ S, x e ≤ ∏ e ∈ S, (1 - x e) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [sum_insert he, prod_insert he]
    have h2 : ∏ e ∈ S, (1 - x e) ≤ 1 :=
      prod_le_one₀ (fun e _ => sub_nonneg.2 (h1 e)) fun e _ => by linarith [h0 e]
    have h3 : 0 ≤ ∏ e ∈ S, (1 - x e) := prod_nonneg fun e _ => sub_nonneg.2 (h1 e)
    nlinarith [h0 e, h1 e]

lemma exp_sub_one_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : Real.exp u - 1 ≤ 2 * u := by
  have h := Real.abs_exp_sub_one_le (x := u) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at h
  exact (le_abs_self _).trans h

/-- A sum over a union is at most the sum of the sums. -/
lemma sum_biUnion_le {κ T : Type} [DecidableEq T] (S : Finset κ) (U : κ → Finset T) {f : T → ℝ}
    (hf : ∀ y, 0 ≤ f y) : ∑ y ∈ S.biUnion U, f y ≤ ∑ i ∈ S, ∑ y ∈ U i, f y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h := sum_union_inter (s₁ := U i) (s₂ := S.biUnion U) (f := f)
    have h0 : 0 ≤ ∑ y ∈ U i ∩ S.biUnion U, f y := sum_nonneg fun y _ => hf y
    linarith

section

variable (Pr : FinProd) (bad₁ : Pr.ι → Pr.Outcome → Prop) (bad₂ : Pr.ι → Pr.ι → Pr.Outcome → Prop)

/-- All the events. -/
def ev : Pr.ι ⊕ (Pr.ι × Pr.ι) → Pr.Outcome → Prop := Sum.elim bad₁ fun p => bad₂ p.1 p.2

/-- The variables read by an event. -/
def dp : Pr.ι ⊕ (Pr.ι × Pr.ι) → Finset Pr.ι := Sum.elim (fun i => {i}) fun p => {p.1, p.2}

/-- The parameter of an event: twice its probability. -/
noncomputable def par (e : Pr.ι ⊕ (Pr.ι × Pr.ι)) : ℝ := 2 * Pr.prob (ev Pr bad₁ bad₂ e)

variable {bad₁ bad₂} {σ : ℝ} (hσ : 48 * σ ≤ 1) (h₁ : ∀ i, Pr.prob (bad₁ i) ≤ σ)
  (h₂ : ∀ i, ∑ j, Pr.prob (bad₂ i j) ≤ σ) (h₃ : ∀ j, ∑ i, Pr.prob (bad₂ i j) ≤ σ)

lemma par_nonneg (e : Pr.ι ⊕ (Pr.ι × Pr.ι)) : 0 ≤ par Pr bad₁ bad₂ e :=
  mul_nonneg (by norm_num) (Pr.prob_nonneg _)

include hσ h₁ h₂ h₃

/-- The parameters met by one variable. -/
lemma par_var (i : Pr.ι) : ∑ e ∈ univ.filter (fun e => i ∈ dp Pr e), par Pr bad₁ bad₂ e ≤ 1 / 8 := by
  rw [sum_filter, Fintype.sum_sum_type]
  have e1 : ∑ i', (if i ∈ dp Pr (Sum.inl i') then par Pr bad₁ bad₂ (Sum.inl i') else 0) ≤ 2 * σ := by
    rw [sum_eq_single i]
    · rw [if_pos (by simp [dp])]
      exact mul_le_mul_of_nonneg_left (h₁ i) (by norm_num)
    · intro j _ hj
      exact if_neg (by simpa [dp] using hj.symm)
    · exact fun h => absurd (mem_univ _) h
  have e2 : ∑ p : Pr.ι × Pr.ι, (if i ∈ dp Pr (Sum.inr p) then par Pr bad₁ bad₂ (Sum.inr p) else 0) ≤
      2 * σ + 2 * σ := by
    calc _ ≤ ∑ p : Pr.ι × Pr.ι, ((if p.1 = i then 2 * Pr.prob (bad₂ p.1 p.2) else 0) +
          if p.2 = i then 2 * Pr.prob (bad₂ p.1 p.2) else 0) := by
          refine sum_le_sum fun p _ => ?_
          have h0 : 0 ≤ 2 * Pr.prob (bad₂ p.1 p.2) := mul_nonneg (by norm_num) (Pr.prob_nonneg _)
          have h4 : par Pr bad₁ bad₂ (Sum.inr p) = 2 * Pr.prob (bad₂ p.1 p.2) := rfl
          rw [h4]
          by_cases hp : i ∈ dp Pr (Sum.inr p)
          · rw [if_pos hp]
            have h5 : i = p.1 ∨ i = p.2 := by simpa [dp] using hp
            rcases h5 with h5 | h5
            · rw [if_pos h5.symm]; split_ifs <;> linarith
            · rw [if_pos h5.symm]; split_ifs <;> linarith
          · rw [if_neg hp]; split_ifs <;> linarith
      _ = 2 * ∑ j, Pr.prob (bad₂ i j) + 2 * ∑ j, Pr.prob (bad₂ j i) := by
          rw [sum_add_distrib]
          congr 1
          · rw [Fintype.sum_prod_type, sum_eq_single i]
            · simp [mul_sum]
            · intro j _ hj; exact sum_eq_zero fun j' _ => if_neg hj
            · exact fun h => absurd (mem_univ _) h
          · rw [Fintype.sum_prod_type_right, sum_eq_single i]
            · simp [mul_sum]
            · intro j _ hj; exact sum_eq_zero fun j' _ => if_neg hj
            · exact fun h => absurd (mem_univ _) h
      _ ≤ 2 * σ + 2 * σ := by linarith [h₂ i, h₃ i]
  linarith

/-- The parameters met by a set of variables. -/
lemma par_set (S : Finset Pr.ι) : ∑ e ∈ univ.filter (fun e => ¬ Disjoint S (dp Pr e)),
    par Pr bad₁ bad₂ e ≤ S.card * (1 / 8) := by
  have h : (univ.filter fun e => ¬ Disjoint S (dp Pr e)) ⊆
      S.biUnion fun i => univ.filter fun e => i ∈ dp Pr e := by
    intro e he
    obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.1 (mem_filter.1 he).2
    exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, hi'⟩⟩
  calc _ ≤ ∑ e ∈ S.biUnion fun i => univ.filter fun e => i ∈ dp Pr e, par Pr bad₁ bad₂ e :=
        sum_le_sum_of_subset_of_nonneg h fun e _ _ => par_nonneg Pr e
    _ ≤ ∑ i ∈ S, ∑ e ∈ univ.filter (fun e => i ∈ dp Pr e), par Pr bad₁ bad₂ e := by
        exact sum_biUnion_le _ _ (f := par Pr bad₁ bad₂) fun e => par_nonneg Pr e
    _ ≤ ∑ _i ∈ S, (1 / 8 : ℝ) := sum_le_sum fun i _ => par_var Pr hσ h₁ h₂ h₃ i
    _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma par_lt (e : Pr.ι ⊕ (Pr.ι × Pr.ι)) : par Pr bad₁ bad₂ e ≤ 1 / 8 := by
  obtain ⟨i, hi⟩ : ∃ i, i ∈ dp Pr e := by
    rcases e with i | p
    · exact ⟨i, by simp [dp]⟩
    · exact ⟨p.1, by simp [dp]⟩
  refine le_trans ?_ (par_var Pr hσ h₁ h₂ h₃ i)
  exact single_le_sum (f := par Pr bad₁ bad₂) (fun e _ => par_nonneg Pr e) (mem_filter.2 ⟨mem_univ e, hi⟩)

end

end Toolbox.Paths
