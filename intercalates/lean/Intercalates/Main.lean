module

public import Intercalates.Steps

@[expose] public section

/-!
# From the intermediate results to the statements

`Results` collects the intermediate results; `theoremNormal_of_results` and `theoremMean_of_results` deduce the two
theorems from it and from the two statements of `LatinSeq/Statement.lean`. `Results`,
`TheoremTVLinear` and `TheoremEntropyLinear` are explicit hypotheses here; they are proved in
`Intercalates/TheoremNormal.lean` and `LatinSeq/Theorem.lean`.
-/

namespace Intercalates

/-- The intermediate results. -/
structure Results : Prop where
  edge : EdgeProbability
  crude : CrudeContaining
  expansion : Expansion
  moments : StepMoments
  variance : StepVariance
  regular : StepRegular
  coloured : StepColoured
  motif : StepMotif
  codegree : StepCodegree
  collision : StepCollision
  squares : StepSquares
  meanRow : StepMeanRow
  varianceAny : StepVarianceAny
  opposite : StepOpposite
  meanConc : StepMeanConc
  cov : StepCov
  fourth : StepFourth
  blocks : StepBlocks
  assembly : StepAssembly
  expMoment : StepExpMoment
  mean : StepMean

/-- Sections 1 to 4. -/
theorem proposition12_of_results (R : Results) : Proposition12 := by
  have mom := R.moments R.expansion
  have var := R.variance mom
  have reg := R.regular R.edge
  have mot := R.motif (R.coloured R.expansion)
  have cod := R.codegree mot
  have any := R.varianceAny mom var
  have opp := R.opposite R.expansion var reg mot cod (R.collision mom var) (R.squares R.expansion var reg) any
  exact R.blocks (R.meanConc R.expansion reg opp (R.meanRow R.expansion)) (R.cov mom var reg cod opp any) (R.fourth mom reg)

/-- **Theorem A, limit law**, from the comparison in total variation. -/
theorem theoremNormal_of_results (R : Results) (h : LatinSeq.TheoremTVLinear) : TheoremNormal :=
  R.assembly (proposition12_of_results R) h

/-- **Theorem A, mean**, from the comparison in relative entropy. -/
theorem theoremMean_of_results (R : Results) (h : LatinSeq.TheoremEntropyLinear) : TheoremMean :=
  R.mean (R.expMoment R.crude (R.varianceAny (R.moments R.expansion) (R.variance (R.moments R.expansion))))
    (R.meanRow R.expansion) h

end Intercalates
