module

public import SpectralFactors.Far.Plan
public import SpectralFactors.Far.Threshold
public import SpectralFactors.Far.Transfer

@[expose] public section

/-! Count factorizations when every cut misses many edges. -/

namespace SpectralFactors.Far

open Finset Real
open scoped Classical

noncomputable section

/-- The non-bipartite branch needs only the independent existence theorem
for expanding residual graphs. All thresholds are uniform in the order. -/
theorem lowerBound : BoundaryExistence →
    ∃ b : ℝ, 0 < b ∧ ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∃ d₀ : ℕ, LowerStep False b b c K d₀ :=
  assemble arithmetic threshold transfer residual
end

end SpectralFactors.Far
