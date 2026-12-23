module

public import Mathlib

@[expose] public section

/-!
# Finite probability spaces
-/

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset

/-- A finite product probability space: finitely many independent variables with finitely many values. -/
structure FinProd where
  ι : Type
  [instFι : Fintype ι]
  [instDι : DecidableEq ι]
  Ω : ι → Type
  [instFΩ : ∀ i, Fintype (Ω i)]
  [instDΩ : ∀ i, DecidableEq (Ω i)]
  p : ∀ i, Ω i → ℝ
  p_nonneg : ∀ i a, 0 ≤ p i a
  p_sum : ∀ i, ∑ a, p i a = 1

attribute [instance] FinProd.instFι FinProd.instDι FinProd.instFΩ FinProd.instDΩ

namespace FinProd

variable (P : FinProd)

/-- The outcomes. -/
abbrev Outcome := ∀ i, P.Ω i

/-- Probability of an outcome. -/
noncomputable def weight (ω : P.Outcome) : ℝ := ∏ i, P.p i (ω i)

open Classical in
/-- Probability of an event. -/
noncomputable def prob (A : P.Outcome → Prop) : ℝ := ∑ ω, if A ω then P.weight ω else 0

/-- Expectation. -/
noncomputable def expect (f : P.Outcome → ℝ) : ℝ := ∑ ω, P.weight ω * f ω

/-- The event depends only on the variables in `S`. -/
def DependsOn {β : Sort*} (f : P.Outcome → β) (S : Set P.ι) : Prop :=
  ∀ ω ω' : P.Outcome, (∀ i ∈ S, ω i = ω' i) → f ω = f ω'

lemma weight_nonneg (ω : P.Outcome) : 0 ≤ P.weight ω :=
  Finset.prod_nonneg fun i _ => P.p_nonneg i (ω i)

lemma sum_weight : ∑ ω, P.weight ω = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i a => P.p i a)]
  simp [P.p_sum]

end FinProd

/-- A probability law with finite support. -/
structure FinDist (β : Type*) where
  supp : Finset β
  w : β → ℝ
  w_nonneg : ∀ b ∈ supp, 0 ≤ w b
  w_sum : ∑ b ∈ supp, w b = 1

open Classical in
/-- Probability of an event. -/
noncomputable def FinDist.prob {β : Type*} (μ : FinDist β) (A : β → Prop) : ℝ :=
  ∑ b ∈ μ.supp, if A b then μ.w b else 0

end RuskeySavage
