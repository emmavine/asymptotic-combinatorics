module

public import Intercalates.Main
public import Intercalates.Lemma2C
public import Intercalates.Moments.Main
public import Intercalates.Regular.Main
public import Intercalates.Coloured.Edges
public import Intercalates.Coloured.Codegree
public import Intercalates.Squares.Main
public import Intercalates.Opposite.Main
public import Intercalates.Cov.Step
public import Intercalates.Fourth.Main
public import Intercalates.Blocks.Main
public import Intercalates.Assembly.Main
public import Intercalates.ExpMoment.Main
public import Intercalates.Mean.Main
public import LatinSeq.Theorem

@[expose] public section

/-!
# Theorem A, limit law, without hypothesis

`(X - n(n-1)/4) / n` tends in distribution to `N(0, 1/4)`, for the number `X` of intercalates of a uniformly random Latin
square of order `n`. The statement is in `Statement.lean`.
-/

namespace Intercalates

/-- Every intermediate result is proved. -/
theorem results : Results where
  edge := edgeProbability
  crude := crudeContaining
  expansion := expansion
  moments := Moments.stepMoments
  variance := Moments.stepVariance
  regular := Regular.stepRegular
  coloured := Coloured.stepColoured
  motif := Coloured.stepMotif
  codegree := Coloured.stepCodegree
  collision := Squares.stepCollision
  squares := Squares.stepSquares
  meanRow := Opposite.stepMeanRow
  varianceAny := Opposite.stepVarianceAny
  opposite := Opposite.stepOpposite
  meanConc := Cov.stepMeanConc
  cov := Cov.stepCov
  fourth := Fourth.stepFourth
  blocks := Blocks.stepBlocks
  assembly := Assembly.stepAssembly
  expMoment := ExpMoment.stepExpMoment
  mean := Mean.stepMean

theorem theoremNormal : TheoremNormal := theoremNormal_of_results results LatinSeq.theoremTVLinear

end Intercalates
