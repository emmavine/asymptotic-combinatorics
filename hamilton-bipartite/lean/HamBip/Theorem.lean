module

public import HamBip.Main
public import HamBip.Dec.Main
public import HamBip.Zero.Main
public import HamBip.Zero.HamCount
public import HamBip.Count.Main
public import HamBip.Count.All
public import HamBip.Count.Avoid
public import HamBip.Count.Forest
public import HamBip.Pair.Main
public import HamBip.Balance.Main
public import HamBip.Cross.Main
public import HamBip.Block.Main
public import HamBip.Taylor.Templates
public import HamBip.Conc.Main
public import HamBip.Const.Main
public import HamBip.Cmp.Main
public import HamBip.Cmp.Xw
public import HamBip.Low.TwoBlocks
public import HamBip.Low.Main

/-!
# The theorem

`mainTheorem` has no hypothesis: every step of `Steps.lean` is proved. The statement is in `Statement.lean`.
-/

@[expose] public section

namespace HamBip

/-- All the steps. -/
theorem results : Results where
  hamCount := Zero.hamCount
  avoid := Count.avoidH
  containAll := Count.containAll
  containDense := Count.containDense
  forest := Count.forestCount
  integral := LongC.integralFormula
  twoCycles := LongC.stepTwoCycles
  edge := LongC.stepEdge
  onePair := Pair.onePair
  balance := Balance.signBalance
  decoupling := Dec.stepDecoupling
  cross := Cross.stepCross
  smallBlock := Block.stepSmallBlockH
  zeroFree := Zero.stepZeroFreeH
  taylor := Tay.stepTaylorH
  templates := Tay.stepTemplatesH
  dense := Conc.stepDenseH
  concentration := Conc.stepConcentrationH
  ratio := Const.stepRatio
  twoBlocks := Low.stepTwoBlocksH
  gain := Low.stepGainH
  lower := Low.stepLowerH
  comparison := Cmp.stepComparisonH
  xw := Cmp.stepXwH

/-- **Theorem A and Corollary B.** `⌊n/2⌋` given disjoint pairs of rows of a uniformly random Latin square of order `n` are all Hamiltonian with
probability `(1 + o(1)) (e/n)^⌊n/2⌋`; `K_{n,n}` has `(1 + o(1)) L_n / ⌊n/2⌋! (e/(2n))^⌊n/2⌋` Hamiltonian decompositions. -/
theorem mainTheorem : MainTheorem := mainTheorem_of_steps results

theorem theoremPairs : TheoremPairs := mainTheorem.1
theorem theoremDecomp : TheoremDecomp := mainTheorem.2

end HamBip
