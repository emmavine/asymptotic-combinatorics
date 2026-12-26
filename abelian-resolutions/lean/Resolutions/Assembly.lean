module

public import Resolutions.Main
public import Resolutions.AssemblyMain
public import Resolutions.Closing.Main
public import Resolutions.Core.Main
public import Resolutions.Even.Final
public import Resolutions.Exchange.Main
public import Resolutions.Final.Main
public import Resolutions.Greedy.Main
public import Resolutions.Install.Main
public import Resolutions.Labels.Final
public import Resolutions.Labels.Lists
public import Resolutions.Moves.Main
public import Resolutions.Typical.Main
public import Resolutions.Upper.Main
public import Resolutions.Weights.Main
public import Resolutions.Wide.Final

/-!
# The assembly: no hypothesis is left

`Results` (`Main.lean`) is proved. `main : TheoremMain` (`StatementMain.lean`) unites the theorems A and B, the corollary C and the
prescribed lines, with one exponent `c`; the existence and the converse are stated explicitly.
-/

@[expose] public section

namespace Resolutions

theorem results : Results where
  upper := UpperP.upperPacking
  typical := Typ.typical
  closing := ClosingP.stepClosing
  weights := Wts.weights
  greedy := GreedyMProof.stepGreedy
  wide := WideP.stepWide
  moves := Mov.stepMoves
  labels := Lab.stepLabels
  lists := Lab.stepLists
  exchanges := Exch.exchanges
  install := Inst.stepInstall
  core := Cor.stepCore
  zeroSum := FinalP.stepZeroSum
  geometries := FinalP.stepGeometries

/-- **Theorem B**: zero-sum triples with prescribed gaps. -/
theorem zeroSum : TheoremZeroSum := zeroSum_of results

/-- **Theorem A**: the resolutions of `PG(2d-1, 2)` and of `AG(d, 3)`. -/
theorem geometries : TheoremGeometries := geometries_of results

/-- **Corollary C**: the lines of `PG(2d, 2)`. -/
theorem even : TheoremEven := even_of results EvenP.stepEven

/-- **The main theorem.** -/
theorem main : TheoremMain := main_of zeroSum geometries even

end Resolutions
