module

public import Mathlib

@[expose] public section

/-!
# The statements of two classical bounds for permanents

Brégman's bound and a weak form of the van der Waerden bound. This is the part of the file `GrayCodes/Definitions.lean` of
gray-codes/lean which is needed here.
-/

namespace GrayCodes

open Equiv

/-- **Brégman bound** (formerly the Minc conjecture), in the form "row sums at most `d`". It follows from Brégman's theorem
`per A ≤ ∏ (rᵢ!)^(1/rᵢ)`, since `r ↦ (r!)^(1/r)` is increasing. Proved in `GrayCodes/Bregman.lean`. -/
def BregmanBound : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R] (d : ℕ),
    0 < d → (∀ a, (Finset.univ.filter (R a)).card ≤ d) →
      ((Finset.univ.filter fun σ : Perm α => ∀ a, R a (σ a)).card : ℝ) ≤
        ((d.factorial : ℕ) : ℝ) ^ ((Fintype.card α : ℝ) / d)

/-- **Van der Waerden bound** (theorem of Egorychev and Falikman), in the weak form `per A ≥ (d/e)^n` for a `d`-regular 0-1
matrix. Proved in `GrayCodes/VanDerWaerden.lean`. -/
def VdWBound : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R] (d : ℕ),
    (∀ a, (Finset.univ.filter (R a)).card = d) →
    (∀ b, (Finset.univ.filter fun a => R a b).card = d) →
      ((d : ℝ) / Real.exp 1) ^ (Fintype.card α) ≤
        ((Finset.univ.filter fun σ : Perm α => ∀ a, R a (σ a)).card : ℝ)

end GrayCodes
