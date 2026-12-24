module

public import Mathlib

/-!
# The random multi-index assignment problem: the definitions

There are `n ^ k` cells `(i₁, …, i_k)`, seen here as pairs `(i₁, (i₂, …, i_k))`. An assignment is a
set of `n` cells which uses every value of every index exactly once; it is given by `k - 1`
permutations (see `isPerfect_iff` in `Audit/Sanity.lean`). The costs of the cells are independent exponential variables of
mean one, and `minCost` is the least cost of an assignment.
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

/-! ## Sanity checks on the statement -/

instance : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos

instance : IsProbabilityMeasure (costLaw k n) := by unfold costLaw; infer_instance

/-- The infimum is attained. -/
theorem exists_minCost (w : Cell k n → ℝ) : ∃ σ, minCost w = cost w σ := by
  obtain ⟨σ, hσ⟩ := exists_eq_ciInf_of_finite (f := cost w)
  exact ⟨σ, hσ.symm⟩

theorem minCost_le (w : Cell k n → ℝ) (σ : Assignment k n) : minCost w ≤ cost w σ :=
  ciInf_le (Set.finite_range _).bddBelow σ

theorem measurable_minCost : Measurable (minCost : (Cell k n → ℝ) → ℝ) := by
  unfold minCost cost
  refine Measurable.iInf fun σ => ?_
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply _

theorem measurableSet_window (K : ℝ) : MeasurableSet (window k n K) := by
  have h : Measurable fun w : Cell k n → ℝ => (n : ℝ) ^ (k - 2) * minCost w :=
    measurable_minCost.const_mul _
  exact (measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)

/-- The cost of an assignment is the sum of the costs of its cells. -/
theorem cost_eq_sum (w : Cell k n → ℝ) (σ : Assignment k n) :
    cost w σ = ∑ e ∈ univ.image (cell σ), w e := by
  rw [sum_image fun i _ i' _ h => congrArg Prod.fst h]; rfl

/-- The number of assignments. -/
theorem card_assignment : Fintype.card (Assignment k n) = n.factorial ^ (k - 1) := by
  simp [Assignment, Fintype.card_perm]

end MultiIndex
