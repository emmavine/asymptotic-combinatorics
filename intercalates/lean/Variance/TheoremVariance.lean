module

public import Variance.Main
public import Variance.Rate.Main
public import Variance.Laws.Crude
public import Variance.Row.Mgf
public import Variance.Trunc.Main
public import Variance.Mean.Step
public import Variance.Star.Main
public import Variance.Tail.Main
public import Variance.Fourth.Main
public import Variance.BlockUI.Main
public import Variance.Moment.Main

@[expose] public section

/-!
# The variance of the number of intercalates, without hypothesis

`Var X = (1/4 + o(1)) n²` for the number `X` of intercalates of a uniformly random Latin square of order `n`.
The statement is in `Statement.lean`.
-/

namespace Variance

/-- Every intermediate result is proved. -/
theorem results : Results where
  rate := Rate.results
  donsker := Laws.donsker
  crude := Laws.crude
  rowMgf := Row.rowMgf
  trunc := Trunc.stepTrunc
  mean := Mean.stepMean
  star := Star.starTail
  tail := Tail.stepTail
  fourth := Fourth.stepFourth
  blockUI := BlockUI.stepBlockUI
  moment := Moment.stepMoment
  variance := Moment.stepVariance

theorem theoremVariance : TheoremVariance := theoremVariance_of_results results

/-- `E ((X - n(n-1)/4) / n)² → 1/4`. -/
theorem theoremSecondMoment : TheoremSecondMoment := by
  have mean := Mean.stepMean Row.rowMgf
  exact Moment.stepMoment (BlockUI.stepBlockUI Rate.entropyRate Laws.donsker Laws.crude
    (Tail.stepTail (Trunc.stepTrunc Row.rowMgf) Star.starTail mean) (Fourth.stepFourth mean))

end Variance
