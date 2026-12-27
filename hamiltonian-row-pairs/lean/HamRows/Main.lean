module

public import HamRows.Steps
public import HamRows.Basic

/-!
# From the intermediate results to the main theorem

`Results` lists the intermediate results. It is an explicit hypothesis: nothing is assumed silently.
-/

@[expose] public section

namespace HamRows

structure Results : Prop where
  liu : Liu
  minorSum : MinorSum
  logDet : LogDet
  pair : StepPair
  near : StepNear
  specTail : SpecTail
  reveal : RevealHam
  regular : RegularReveal
  forbidden : ForbiddenReveal
  coincide : CoincideReveal
  joint : StepJoint
  tails : StepTails
  traceMoments : TraceMoments
  traceExp : StepTraceExp
  meanSquare : StepMeanSquare
  delta : StepDelta
  squares : StepSquares
  firstRows : StepFirstRows
  rowsNormal : StepRowsNormal
  rowsPoisson : StepRowsPoisson
  degree : StepDegree
  uniform : StepUniform
  moments : StepMoments

variable (R : Results)

include R

theorem pairFormula_of : PairFormula := R.pair R.liu R.minorSum R.logDet

theorem pairNear_of : PairNear := R.near R.logDet (pairFormula_of R)

theorem tails_of : Tails := R.tails (R.joint R.reveal R.regular R.forbidden R.coincide)

theorem meanSquare_of : MeanSquare :=
  R.meanSquare R.logDet (pairFormula_of R) (pairNear_of R) R.specTail R.traceMoments (R.traceExp R.traceMoments)

theorem delta_of : DeltaSmall := R.delta (pairNear_of R) (meanSquare_of R)

theorem firstRows_of : FirstRows :=
  R.firstRows (pairNear_of R) (delta_of R) (tails_of R) (R.squares (pairNear_of R) (delta_of R) (tails_of R))

theorem rowsNormal_of : TheoremRowsNormal := R.rowsNormal (firstRows_of R)

theorem moments_of : TheoremMean ∧ TheoremVariance :=
  R.moments (R.uniform (pairNear_of R) (delta_of R) (tails_of R) (firstRows_of R)) (normal_of_rows (rowsNormal_of R))

theorem main_of : TheoremMain :=
  ⟨⟨(moments_of R).1, (moments_of R).2, normal_of_rows (rowsNormal_of R)⟩,
    ⟨rowsNormal_of R, R.rowsPoisson (pairNear_of R) (delta_of R) (tails_of R)⟩, R.degree (pairNear_of R) (meanSquare_of R)⟩

end HamRows
