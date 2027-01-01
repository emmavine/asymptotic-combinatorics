module

public import SpectralFactors.Nibble.Coins

@[expose] public section

/-! Upper bound for a specified set of marked blocks. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals

/-- Set of all marked coordinates. -/
def marks {I : Type} [Fintype I] (ω : I → Bool) : Finset I :=
  univ.filter fun i => ω i = true

@[simp] lemma mem_marks {I : Type} [Fintype I] {ω : I → Bool} {i : I} :
    i ∈ marks ω ↔ ω i = true := by simp [marks]

lemma marks_injective {I : Type} [Fintype I] : Function.Injective (marks (I := I)) := by
  intro ω η h
  funext i
  have hh : ω i = true ↔ η i = true := by rw [← mem_marks, ← mem_marks, h]
  cases h₁ : ω i <;> cases h₂ : η i <;> simp_all

namespace Coins

variable {I : Type} [Fintype I] (R : Coins I)

lemma positive_active (ω : I → Bool) (hw : R.space.weight ω ≠ 0) :
    marks ω ⊆ R.active := by
  intro i hi
  by_contra hn
  apply hw
  refine prod_eq_zero (mem_univ i) ?_
  change (if ω i then R.bias i else 1 - R.bias i) = 0
  simp [mem_marks.mp hi, bias, hn]

lemma weight_bound (ω : I → Bool) :
    R.space.weight ω ≤ exp (-R.rate * R.active.card) *
      (R.rate * exp R.rate) ^ (marks ω).card := by
  let g (i : I) := if i ∈ R.active then exp (-R.rate) else (1 : ℝ)
  let f (i : I) := if ω i = true then R.rate * exp R.rate else (1 : ℝ)
  have hn := R.nonneg
  have hp (i : I) : R.space.p i (ω i) ≤ g i * f i := by
    change (if ω i then R.bias i else 1 - R.bias i) ≤ _
    by_cases ha : i ∈ R.active
    · cases hw : ω i
      · simp [bias, g, f, ha, hw]
      · simp only [↓reduceIte, g, f, ha, hw]
        rw [mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]
        exact R.bias_le_rate i
    · cases hw : ω i <;> simp [bias, g, f, ha, hw]
      positivity
  refine le_trans (prod_le_prod₀ (fun i _ => R.space.p_nonneg i (ω i)) (fun i _ => hp i)) ?_
  rw [prod_mul_distrib]
  have hg : (∏ i, g i) = exp (-R.rate * R.active.card) := by
    unfold g
    rw [← prod_filter, show univ.filter (· ∈ R.active) = R.active by ext; simp, prod_const,
      ← Real.exp_nat_mul, mul_comm]
  have hf : (∏ i, f i) = (R.rate * exp R.rate) ^ (marks ω).card := by
    unfold f marks
    rw [← prod_filter, prod_const]
  rw [hg, hf]

lemma mass_bound (A : (I → Bool) → Prop) (s : Finset (Finset I))
    (h : ∀ ω, R.space.weight ω ≠ 0 → A ω → marks ω ∈ s) :
    R.space.prob A ≤ exp (-R.rate * R.active.card) *
      ∑ S ∈ s, (R.rate * exp R.rate) ^ S.card := by
  let t := univ.filter fun ω : I → Bool => R.space.weight ω ≠ 0 ∧ A ω
  let f := fun S : Finset I => (R.rate * exp R.rate) ^ S.card
  have hn := R.nonneg
  have hsub : t.image marks ⊆ s := by
    intro S hS
    obtain ⟨ω,hω,rfl⟩ := mem_image.mp hS
    exact h ω (mem_filter.mp hω).2.1 (mem_filter.mp hω).2.2
  calc
    _ = ∑ ω ∈ t, R.space.weight ω := by
      rw [FinProd.prob_eq, sum_filter]
      refine sum_congr rfl fun ω _ => ?_
      by_cases hw : R.space.weight ω = 0 <;> simp [hw]
    _ ≤ ∑ ω ∈ t, exp (-R.rate * R.active.card) * f (marks ω) :=
      sum_le_sum fun ω _ => R.weight_bound ω
    _ = exp (-R.rate * R.active.card) * ∑ S ∈ t.image marks, f S := by
      rw [sum_image marks_injective.injOn, mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold f; positivity)

end Coins

end

end SpectralFactors.Nibble
