module

public import Intercalates.Statement

@[expose] public section

/-!
# Statement: the variance of the number of intercalates of a uniform Latin square

This file uses Mathlib, `LatinSeq/Statement.lean` (the definition of a Latin square) and `Intercalates/Statement.lean`
(`numIntercalates`, and `mean n`, the expectation under the uniform law on the Latin squares of order `n`). It only
states; the proofs are in `Variance/TheoremVariance.lean`.
-/

namespace Variance

open Filter Intercalates
open scoped Topology

-- The numeral `4` contains a proof of `Nat.AtLeastTwo 4`. In `Challenge.lean` Lean shares the one of
-- `Intercalates.TheoremNormal`; this line does the same here, so that the definitions are identical, not only equal.
set_option linter.auxLemma false in
attribute [local instance] Intercalates.TheoremNormal._proof_1

/-- The variance of the number of intercalates of a uniformly random Latin square of order `n`. -/
noncomputable def variance (n : ℕ) : ℝ :=
  mean n (fun F => ((numIntercalates F : ℝ) - mean n fun F => (numIntercalates F : ℝ)) ^ 2)

/-- `Var X = (1/4 + o(1)) n²`. -/
def TheoremVariance : Prop := Tendsto (fun n : ℕ => variance n / (n : ℝ) ^ 2) atTop (𝓝 (1 / 4))

/-- `E ((X - n(n-1)/4) / n)² → 1/4`. -/
def TheoremSecondMoment : Prop :=
  Tendsto (fun n : ℕ => mean n fun F => (((numIntercalates F : ℝ) - (n : ℝ) * ((n : ℝ) - 1) / 4) / n) ^ 2)
    atTop (𝓝 (1 / 4))

end Variance
