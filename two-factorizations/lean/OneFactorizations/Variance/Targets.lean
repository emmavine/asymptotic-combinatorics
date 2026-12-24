module

public import OneFactorizations.Steps

@[expose] public section

/-!
# The relative variance
-/

namespace OneFactorizations.Variance

open Finset Filter OneFactorizations
open scoped Classical Topology

noncomputable section

/-- The relative variance of the number of perfect matchings under `μ_j`. -/
def relVar (n j : ℕ) : ℝ := Emu (2 * n) j fun G => ((Z G : ℝ) / zbar (2 * n) j - 1) ^ 2

end

end OneFactorizations.Variance
