module

public import Variance.Rate.Sparse
public import Variance.Rate.Gauss
public import Variance.Rate.Small
public import Variance.Rate.Two
public import Variance.Rate.MeanUp
public import Variance.Rate.Conc
public import Variance.Rate.LowerB
public import Variance.Rate.Compar
public import Variance.Rate.Entropy

@[expose] public section

/-!
# The relative entropy of the first `t ≤ n - b` rows is `O(n^(-1/800))`
-/

namespace Variance.Rate

theorem results : Results where
  sparse := sparseRate
  gauss := gaussRate
  smallBlock := stepSmallBlock
  twoBlocks := stepTwoBlocks
  gain := stepGain
  meanUpper := stepMeanUpper
  concentration := stepConcentration
  lower := stepLower
  comparison := stepComparison
  entropy := stepEntropy

theorem entropyRate : EntropyRate := entropyRate_of results

end Variance.Rate
