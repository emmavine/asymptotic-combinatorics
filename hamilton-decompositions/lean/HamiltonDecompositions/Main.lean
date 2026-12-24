module

public import HamiltonDecompositions.LemmaH
public import HamiltonDecompositions.AcyclicCells
public import HamiltonDecompositions.HamCount
public import HamiltonDecompositions.Gain
public import HamiltonDecompositions.TemplatesReduction
public import HamiltonDecompositions.Lower
public import HamiltonDecompositions.XwBound
public import HamiltonDecompositions.ComparisonLog
public import HamiltonDecompositions.Concentration
public import HamiltonDecompositions.SmallBlockFinal
public import HamiltonDecompositions.TaylorMain
public import HamiltonDecompositions.DenseMain
public import HamiltonDecompositions.CrossFinal
public import HamiltonDecompositions.DecFinal
public import HamiltonDecompositions.HamRowFinal
public import HamiltonDecompositions.HamZeroMain
public import HamiltonDecompositions.Consistency
public import TwoFactorizations.NormTail
public import TwoFactorizations.NormColours
public import TwoFactorizations.MiddleCount
public import TwoFactorizations.GaussIntegral

/-!
# The main theorem

`mainTheorem`: the number of the ordered Hamilton decompositions of `K_{2n+1}` is equivalent to
`e^(-5/12) ((2n)!)^n (n!/n^n)^(2n+1)`. It has no hypothesis.

Every named proposition of `Steps.lean` is proved. `SparseCount`, `InclusionExpansion`, `NormTailRegular`, `NormTailColours`,
`MiddleCount` and `GaussIntegral` come from the project `twoFactorizations`; the other steps are proved in this project.
Three steps do not follow the first written proof: `StepCross` (`Cross*.lean`, instead of the oriented switchings of section 5.4),
`StepDecoupling` (`Dec*.lean`) and `RowHam` (`HamRow*.lean`).
-/

@[expose] public section

namespace HamiltonDecompositions

/-- **The main theorem.** -/
theorem mainTheorem : MainTheorem :=
  mainTheorem_of_steps TwoFactorizations.sparseCount TwoFactorizations.gaussIntegral TwoFactorizations.inclusionExpansion
    TwoFactorizations.normTailRegular TwoFactorizations.normTailColours TwoFactorizations.Middle.middleCount hamCount
    smallDegrees lemmaH acyclicCells Row.rowHam zeroFree Taylor.taylorForm Crs.stepDecoupling Crs.stepCross stepSmallBlock
    stepTwoBlocks stepGain templates_of_coeffs stepConcentration stepLower stepComparison stepXw stepDense stepProduct

end HamiltonDecompositions
