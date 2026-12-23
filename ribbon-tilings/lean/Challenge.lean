module

public import Mathlib

/-!
# The entropy of long ribbon tilings

This file states the results with Mathlib only. It is the file to read. The proofs are in `Solution.lean`.

A region is any finite set of cells (holes and several connected components are allowed). An `n`-ribbon is the set of
cells of a walk with `n` cells and unit steps to the right or upwards. `tau n` (resp. `mu n`) is the supremum, over all
nonempty tileable regions (resp. rectangles), of the binary logarithm of the number of tilings divided by the number
`|R| / n` of ribbons. `Real.log` is the natural logarithm and `Real.logb 2` the binary one.

Three statements are proved:

* `finiteBounds`: for every `n ≥ 2`, `log₂ ((n+1)/2) ≤ μ_n ≤ τ_n ≤ U_n / log 2`, with `U_n < log n`;
* `explicitLowerBound`: for every `n ≥ 2`, `log (e n / π) - 7 / √n ≤ μ_n log 2`;
* `limits`: `τ_n - log₂ n` and `μ_n - log₂ n` tend to `log₂ (e / π)`.
-/

@[expose] public section

open scoped Real Topology
open Finset Filter

namespace RibbonStatement

/-- A unit square of the plane, identified by its lower left corner. -/
abbrev Cell := ℤ × ℤ

/-- One step of a ribbon: one cell to the right or one cell up. -/
def Step (a b : Cell) : Prop := b = (a.1 + 1, a.2) ∨ b = (a.1, a.2 + 1)

/-- `s` is the set of cells of an `n`-ribbon. -/
def IsRibbon (n : ℕ) (s : Finset Cell) : Prop :=
  ∃ c : Fin n → Cell,
    (∀ (i : Fin n) (h : i.val + 1 < n), Step (c i) (c ⟨i.val + 1, h⟩)) ∧ s = univ.image c

/-- `T` is a tiling of the region `R` by `n`-ribbons: a partition of `R` into `n`-ribbons. -/
def IsTiling (n : ℕ) (R : Finset Cell) (T : Finset (Finset Cell)) : Prop :=
  (∀ s ∈ T, IsRibbon n s) ∧ (T : Set (Finset Cell)).PairwiseDisjoint id ∧ T.biUnion id = R

/-- The number of tilings of `R` by `n`-ribbons. -/
noncomputable def tilingCount (n : ℕ) (R : Finset Cell) : ℕ := {T | IsTiling n R T}.ncard

/-- Binary logarithm of the number of tilings, divided by the number `|R| / n` of ribbons. -/
noncomputable def entropyPerTile (n : ℕ) (R : Finset Cell) : ℝ :=
  Real.logb 2 (tilingCount n R) / ((R.card : ℝ) / n)

/-- The rectangle `[0,a) × [0,b)`. -/
def rect (a b : ℕ) : Finset Cell := Ico (0 : ℤ) a ×ˢ Ico (0 : ℤ) b

/-- Supremum of the entropy per tile over all nonempty tileable finite regions. -/
noncomputable def tau (n : ℕ) : ℝ :=
  sSup {x | ∃ R : Finset Cell, R.Nonempty ∧ 0 < tilingCount n R ∧ x = entropyPerTile n R}

/-- Supremum of the entropy per tile over all nonempty tileable rectangles. -/
noncomputable def mu (n : ℕ) : ℝ :=
  sSup {x | ∃ a b : ℕ, (rect a b).Nonempty ∧ 0 < tilingCount n (rect a b) ∧
    x = entropyPerTile n (rect a b)}

/-- The constant of the upper bound (natural logarithm). -/
noncomputable def U (n : ℕ) : ℝ := -∫ y in (0 : ℝ)..1, Real.log (2 * Real.sin (π * y / (2 * n)))

/-- Bounds valid for every `n ≥ 2`. The first part holds for every finite region, so the suprema `tau` and `mu` are taken
over bounded sets. -/
def FiniteBounds : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ R : Finset Cell, R.Nonempty → entropyPerTile n R ≤ U n / Real.log 2) ∧
  (∀ n : ℕ, 2 ≤ n → Real.logb 2 (((n : ℝ) + 1) / 2) ≤ mu n ∧ mu n ≤ tau n ∧
    tau n ≤ U n / Real.log 2 ∧ U n < Real.log n)

/-- The explicit lower bound `log (e n / π) - 7 / √n ≤ μ_n log 2`. -/
def ExplicitLowerBound : Prop :=
  ∀ n : ℕ, 2 ≤ n → Real.log n + 1 - Real.log π - 7 / Real.sqrt n ≤ mu n * Real.log 2

/-- `τ_n - log₂ n` and `μ_n - log₂ n` both tend to `log₂ (e / π)`. -/
def Limits : Prop :=
  Tendsto (fun n : ℕ => tau n - Real.logb 2 n) atTop (𝓝 (Real.logb 2 (Real.exp 1 / π))) ∧
  Tendsto (fun n : ℕ => mu n - Real.logb 2 n) atTop (𝓝 (Real.logb 2 (Real.exp 1 / π)))


/-- The finite bounds. -/
theorem finiteBounds : FiniteBounds := by
  sorry

/-- The explicit lower bound. -/
theorem explicitLowerBound : ExplicitLowerBound := by
  sorry

/-- The two limits. -/
theorem limits : Limits := by
  sorry

end RibbonStatement
