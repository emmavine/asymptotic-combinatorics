module

public import Variance.Steps
public import Discrepancy.Spread
public import GrayCodes.Bregman
public import GrayCodes.VanDerWaerden

@[expose] public section

/-!
# From the intermediate results to the theorem

`Results` collects the intermediate results. It is an explicit hypothesis here; `Variance/TheoremVariance.lean` proves all
of its fields.
-/

namespace Variance

structure Results : Prop where
  rate : Rate.Results
  donsker : Donsker
  crude : Crude
  rowMgf : RowMgf
  trunc : StepTrunc
  mean : StepMean
  star : StarTail
  tail : StepTail
  fourth : StepFourth
  blockUI : StepBlockUI
  moment : StepMoment
  variance : StepVariance

theorem theoremVariance_of_results (R : Results) : TheoremVariance := by
  have mean := R.mean R.rowMgf
  exact R.variance (R.moment (R.blockUI (Rate.entropyRate_of R.rate) R.donsker R.crude
    (R.tail (R.trunc R.rowMgf) R.star mean) (R.fourth mean)))

end Variance
