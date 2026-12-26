module

public import Intercalates.Lemma2C
public import Intercalates.Moments.Main
public import Intercalates.ExpMoment.Main
public import Intercalates.Mean.Main
public import Intercalates.Opposite.Any
public import LatinSeq.Theorem

@[expose] public section

/-!
# Theorem A, mean, without hypothesis

`E X = n(n-1)/4 + o(n)` for the number `X` of intercalates of a uniformly random Latin square of order `n`.
The statement is in `Statement.lean`.
-/

namespace Intercalates

theorem theoremMean : TheoremMean := by
  have mom := Moments.stepMoments expansion
  have var := Opposite.stepVarianceAny mom (Moments.stepVariance mom)
  exact Mean.stepMean (ExpMoment.stepExpMoment crudeContaining var) (Opposite.stepMeanRow expansion)
    LatinSeq.theoremEntropyLinear

end Intercalates
