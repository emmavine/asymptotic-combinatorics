module

public import RuskeySavage.Foundations.Definitions
public import RuskeySavage.Foundations.FiniteProbability

@[expose] public section

/-!
# Statements of two known theorems

Fink's theorem and McDiarmid's inequality. Both are proved in this library.
-/

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

/-- **Fink's theorem** (statement): every pairing of the vertices of `Q_n`, `n ≥ 2`, is contained in a Hamiltonian cycle
whose other edges are edges of `Q_n`. Proved in `Foundations/Fink/Theorem.lean`. -/
def FinkThm : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ P : Finset (Sym2 (V n)), IsPerfectMatchingOn ⊤ univ P →
    ExtendsInK (Q n) univ P

/-- **McDiarmid's inequality** (statement) for finite product spaces. Proved in `Foundations/McDiarmid.lean`. -/
def McDiarmid : Prop :=
  ∀ (P : FinProd) (f : P.Outcome → ℝ) (c : P.ι → ℝ),
    (∀ i (ω ω' : P.Outcome), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c i) →
    ∀ t : ℝ, 0 < t →
      P.prob (fun ω => t ≤ |f ω - P.expect f|) ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2)

end RuskeySavage
