module

public import Mathlib

/-!
# Counting cyclic Gray codes with a vanishing additive error

This file states the results with Mathlib only. It is the file to read. The proofs are reached through `Solution.lean`.

Let `H n` be the number of unoriented Hamiltonian cycles of the hypercube `Q_n`, that is, of cyclic binary Gray codes of
length `n`, counted up to the starting word and the direction. Two statements are proved:

* `mainTheorem`: there are `C` and `n₀` such that for all `n ≥ n₀`
  `log n - 1 - C * n^(-11/10) ≤ log (H n) / 2^n ≤ log n - 1 + C * log n / n^2`;
* `rootEstimate`: `H n ^ (1 / 2^n) = n / e + O(n^(-1/10))`.

The constants are not explicit. `Real.log` is the natural logarithm, with `Real.log 0 = 0`.

The two `sorry` below are intentional: they are the statements to be proved.
-/

@[expose] public section

namespace GrayFine.Statement

open SimpleGraph Filter Topology

/-- The hypercube `Q_n`: words of `n` bits, adjacent when they differ in exactly one bit. -/
def cube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun _ h => by simp at h⟩

instance (n : ℕ) : DecidableRel (cube n).Adj := fun x y =>
  inferInstanceAs (Decidable (hammingDist x y = 1))

/-- The edge sets of the Hamiltonian cycles of `G`. A cycle is identified with its set of edges, so that neither the
starting point nor the direction of travel is counted. -/
def hamCycleEdgeSets {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  {E | ∃ a : V, ∃ p : G.Walk a a, p.IsHamiltonianCycle ∧ p.edges.toFinset = E}

/-- `H n`: the number of (unoriented) Hamiltonian cycles of `Q_n`, that is, of cyclic binary Gray codes of length `n`
counted up to the starting word and the direction. -/
noncomputable def H (n : ℕ) : ℕ := (hamCycleEdgeSets (cube n)).ncard

/-- Theorem 1 of the paper, first form:
`log n - 1 - C n^(-11/10) ≤ log (H n) / 2^n ≤ log n - 1 + C log n / n^2`. -/
def MainTheorem : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    Real.log n - 1 - C * (n : ℝ) ^ (-(11 / 10) : ℝ) ≤ Real.log (H n) / 2 ^ n ∧
    Real.log (H n) / 2 ^ n ≤ Real.log n - 1 + C * Real.log n / n ^ 2

/-- Theorem 1 of the paper, second form: `H n ^ (1 / 2^n) = n / e + O(n^(-1/10))`. -/
def RootEstimate : Prop :=
  (fun n : ℕ => (H n : ℝ) ^ (1 / (2 : ℝ) ^ n) - n / Real.exp 1)
    =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 10) : ℝ))

end GrayFine.Statement

namespace GrayFine

/-- The logarithm of the number of Hamilton cycles of the cube, divided by the number of vertices. -/
theorem mainTheorem : Statement.MainTheorem := by
  sorry

/-- The root of the number of Hamilton cycles of the cube is `n / e + O(n ^ (-1/10))`. -/
theorem rootEstimate : Statement.RootEstimate := by
  sorry

end GrayFine
