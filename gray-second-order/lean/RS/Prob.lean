module

public import RS.Defs

/-!
# Finite product probability spaces
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset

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

abbrev Outcome := ∀ i, P.Ω i

noncomputable def weight (ω : P.Outcome) : ℝ := ∏ i, P.p i (ω i)

open Classical in

noncomputable def prob (A : P.Outcome → Prop) : ℝ := ∑ ω, if A ω then P.weight ω else 0

noncomputable def expect (f : P.Outcome → ℝ) : ℝ := ∑ ω, P.weight ω * f ω

def DependsOn {β : Sort*} (f : P.Outcome → β) (S : Set P.ι) : Prop :=
  ∀ ω ω' : P.Outcome, (∀ i ∈ S, ω i = ω' i) → f ω = f ω'

lemma weight_nonneg (ω : P.Outcome) : 0 ≤ P.weight ω :=
  Finset.prod_nonneg fun i _ => P.p_nonneg i (ω i)

lemma sum_weight : ∑ ω, P.weight ω = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i a => P.p i a)]
  simp [P.p_sum]

end FinProd

namespace LocalScheme

end LocalScheme

end RuskeySavage
