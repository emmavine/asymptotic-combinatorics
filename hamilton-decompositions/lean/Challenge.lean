module

public import Mathlib

/-!
# The number of Hamilton decompositions of the complete graph: the statement to read

This file imports only Mathlib. A *Hamilton cycle* on a vertex set is described as a graph (no orientation, no starting
point): a connected graph on all the vertices in which every vertex has two neighbours. An *ordered Hamilton
decomposition* of `K_{2n+1}` is a family of `n` numbered Hamilton cycles such that every pair of distinct vertices is an
edge of exactly one of them. The vertices are labelled.

The theorem at the end is the statement to be proved; its `sorry` is intentional. It is proved under the same name in
`HamiltonDecompositions/Main.lean`, imported by `Solution.lean`, with the same definitions
(`HamiltonDecompositions/Statement.lean`). No rate of convergence and no explicit threshold is stated.
-/

@[expose] public section

namespace HamiltonDecompositions

open Filter

/-- A Hamilton cycle on the vertex set `V`, as a graph: connected, and every vertex has exactly two neighbours. -/
def IsHamiltonCycle {V : Type*} (C : SimpleGraph V) : Prop :=
  C.Connected ∧ ∀ v, (C.neighborSet v).ncard = 2

/-- An ordered Hamilton decomposition of `K_{2n+1}`: `n` numbered Hamilton cycles such that every pair of distinct
vertices is an edge of exactly one of them. -/
def IsHamiltonDecomposition {n : ℕ} (C : Fin n → SimpleGraph (Fin (2 * n + 1))) : Prop :=
  (∀ i, IsHamiltonCycle (C i)) ∧ ∀ u v, u ≠ v → ∃! i, (C i).Adj u v

/-- The number of ordered Hamilton decompositions of `K_{2n+1}`. -/
noncomputable def numHamiltonDecompositions (n : ℕ) : ℕ :=
  Nat.card {C : Fin n → SimpleGraph (Fin (2 * n + 1)) // IsHamiltonDecomposition C}

/-- `e^(-5/12) ((2n)!)^n (n!/n^n)^(2n+1)`. -/
noncomputable def mainTerm (n : ℕ) : ℝ :=
  Real.exp (-(5 / 12)) * ((2 * n).factorial : ℝ) ^ n * ((n.factorial : ℝ) / (n : ℝ) ^ n) ^ (2 * n + 1)

/-- **The statement to be proved**: the number of ordered Hamilton decompositions of `K_{2n+1}` is equivalent to
`mainTerm n`. -/
def MainTheorem : Prop :=
  Tendsto (fun n => (numHamiltonDecompositions n : ℝ) / mainTerm n) atTop (nhds 1)

/-- The number of ordered Hamilton decompositions of `K_{2n+1}` is equivalent to `mainTerm n`. -/
theorem mainTheorem : MainTheorem := by
  sorry

end HamiltonDecompositions
