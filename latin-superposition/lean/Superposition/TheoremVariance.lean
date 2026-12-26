module

public import Superposition.Variance
public import Superposition.PairFormula
public import Superposition.MeanPairs
public import Superposition.Link

/-!
# The mean and the variance, without hypothesis
-/

@[expose] public section

namespace Superposition

/-- `Var R = n² σ² + O(n)`, uniformly in the two squares. -/
theorem varianceRate : VarianceRate := varianceRate_of_steps pairFormula tieMoment quadLink meanH

/-- **The variance.** -/
theorem theoremVariance : TheoremVariance := variance_of_rate varianceRate

end Superposition
