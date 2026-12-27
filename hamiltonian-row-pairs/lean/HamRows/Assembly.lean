module

public import HamRows.Main
public import HamRows.Det.Near
public import HamRows.Norm.Main
public import HamRows.Reveal.Main
public import HamRows.Trace.Exp
public import HamRows.Mean.Main
public import HamRows.Squares.Main
public import HamRows.First.Main
public import HamRows.All.Main
public import HamRows.Pois.Main
public import HamRows.Deg.Main
public import HamRows.Unif.Main
public import HamRows.Moments.Main

/-!
# Hamiltonian pairs of rows of random Latin squares: the main theorem, without hypothesis

`main : TheoremMain` contains theorems A, B and C of the article `hamiltonian-row-pairs`. The statement, with all the definitions, is in
`Statement.lean`.
-/

@[expose] public section

namespace HamRows

/-- Every intermediate result is proved. -/
theorem results : Results where
  liu := Det.liu
  minorSum := Det.minorSum
  logDet := Det.logDet
  pair := Det.stepPair
  near := Det.stepNear
  specTail := Nrm.specTail
  reveal := Reveal.revealHam
  regular := Reveal.regularReveal
  forbidden := Reveal.forbiddenReveal
  coincide := Reveal.coincideReveal
  joint := Reveal.stepJoint
  tails := Reveal.stepTails
  traceMoments := Trc.traceMoments
  traceExp := Trc.stepTraceExp
  meanSquare := Msq.stepMeanSquare
  delta := Msq.stepDelta
  squares := Squares.stepSquares
  firstRows := First.stepFirstRows
  rowsNormal := All.stepRowsNormal
  rowsPoisson := Pois.stepRowsPoisson
  degree := Deg.stepDegree
  uniform := Unif.stepUniform
  moments := Moments.stepMoments

/-- **The main theorem.** -/
theorem main : TheoremMain := main_of results

/-- **Theorem A.** -/
theorem theoremA : TheoremMean ∧ TheoremVariance ∧ TheoremNormal := main.1

/-- **Theorem B.** -/
theorem theoremB : TheoremRowsNormal ∧ TheoremRowsPoisson := main.2.1

/-- **Theorem C.** -/
theorem theoremC : TheoremDegree := main.2.2

end HamRows
