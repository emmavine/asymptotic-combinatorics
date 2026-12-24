module

public import TwoFactorizations.NormTail
public import TwoFactorizations.Consistency
public import TwoFactorizations.Gain
public import TwoFactorizations.SmallDegrees
public import TwoFactorizations.MiddleCount
public import TwoFactorizations.TwoBlocks
public import TwoFactorizations.Lower
public import TwoFactorizations.XwBound
public import TwoFactorizations.ComparisonLog
public import TwoFactorizations.NormColours
public import TwoFactorizations.TwoFactorCount
public import TwoFactorizations.SmallBlock
public import TwoFactorizations.Concentration
public import TwoFactorizations.GaussIntegral
public import TwoFactorizations.ZeroFreeMain
public import TwoFactorizations.TaylorMain
public import TwoFactorizations.DenseMain

/-!
# The main theorem

Every step of `Steps.lean` is proved; `mainTheorem` has no hypothesis.
-/

@[expose] public section

namespace TwoFactorizations

/-- The main theorem from the four analytic steps. -/
theorem mainTheorem_of_remaining
    (gauss : GaussIntegral) (zeroFree : ZeroFree) (templates : Templates) (stepDense : StepDense) : MainTheorem :=
  mainTheorem_of_steps smallDegrees sparseCount gauss inclusionExpansion normTailRegular normTailColours zeroFree
    templates Middle.middleCount twoFactorCount stepSmallBlock stepTwoBlocks stepGain stepConcentration stepLower
    stepComparison stepXw stepDense stepProduct

/-- The step `StepDense`. Its proof uses `TaylorForm`, which is stronger than the hypothesis `Templates` offered by
`StepDense`. -/
theorem stepDense : StepDense :=
  fun ie _ zf _ => Dense.denseExpansion_of_taylorForm ie zf Taylor.taylorForm

/-- **The main theorem**: the number of ordered two-factorizations of `K_{2n+1}` is equivalent to `mainTerm n`
and to `explicitTerm n`. -/
theorem mainTheorem : MainTheorem :=
  mainTheorem_of_remaining gaussIntegral zeroFree (templates_of_coeffs Taylor.taylorForm) stepDense

end TwoFactorizations
