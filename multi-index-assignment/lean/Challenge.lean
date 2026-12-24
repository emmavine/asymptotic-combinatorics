module

public import Mathlib

/-!
# The random multi-index assignment problem

This file states the results with Mathlib only. It is the file to read. The proofs are in `Solution.lean`.

Fix `k ≥ 3`. There are `n^k` cells `(i₁, …, i_k)`, seen here as pairs `(i₁, (i₂, …, i_k))`. An assignment is a set of
`n` cells which uses every value of every index exactly once; such a set is given by `k - 1` permutations. The costs of
the cells are independent exponential variables of mean one, and `C = minCost` is the least cost of an assignment. The
theorem: with probability tending to one as `n → ∞`,

`e^{k-2} + 1/4 ≤ n^{k-2} C ≤ e^{k-2} + 18`.

The constants `1/4` and `18` do not depend on `k`. Nothing is claimed when `k` grows with `n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace MultiIndex

/-- The cells `(i₁, (i₂, …, i_k))`. -/
abbrev Cell (k n : ℕ) := Fin n × (Fin (k - 1) → Fin n)

/-- An assignment: `k - 1` permutations. -/
abbrev Assignment (k n : ℕ) := Fin (k - 1) → Equiv.Perm (Fin n)

variable {k n : ℕ}

/-- The cell of the assignment `σ` whose first index is `i`. -/
def cell (σ : Assignment k n) (i : Fin n) : Cell k n := (i, fun j => σ j i)

/-- The cost of an assignment. -/
def cost (w : Cell k n → ℝ) (σ : Assignment k n) : ℝ := ∑ i, w (cell σ i)

/-- The least cost of an assignment (a minimum over a finite nonempty set). -/
noncomputable def minCost (w : Cell k n → ℝ) : ℝ := ⨅ σ, cost w σ

/-- Independent exponential costs of mean one. -/
noncomputable def costLaw (k n : ℕ) : Measure (Cell k n → ℝ) := Measure.pi fun _ => expMeasure 1

/-- The event `e^{k-2} + 1/4 ≤ n^{k-2} C ≤ e^{k-2} + K`. -/
def window (k n : ℕ) (K : ℝ) : Set (Cell k n → ℝ) :=
  {w | Real.exp ((k : ℝ) - 2) + 1 / 4 ≤ (n : ℝ) ^ (k - 2) * minCost w ∧
    (n : ℝ) ^ (k - 2) * minCost w ≤ Real.exp ((k : ℝ) - 2) + K}

/-- The theorem with a given constant `K`: for every fixed `k ≥ 3`, the window has probability
tending to one. -/
def StatementWith (K : ℝ) : Prop :=
  ∀ k : ℕ, 3 ≤ k → Tendsto (fun n => (costLaw k n).real (window k n K)) atTop (𝓝 1)

/-- The theorem with an unspecified absolute constant (independent of `k`). -/
def MainStatement : Prop := ∃ K : ℝ, StatementWith K

/-- The theorem with the constant `18`. -/
def MainStatement18 : Prop := StatementWith 18

/-! ## The theorems -/

/-- **Main theorem**, with the constant `18`. -/
theorem mainStatement18 : MainStatement18 := by sorry

/-- **Main theorem**, with an unspecified absolute constant. -/
theorem mainStatement : MainStatement := by sorry

end MultiIndex
