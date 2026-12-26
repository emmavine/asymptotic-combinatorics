module

public import Groups.Main
public import Groups.Freedman.Main
public import Groups.Greedy.Main
public import Groups.Install.Main
public import Groups.Core.Main
public import Groups.Labels.Main
public import Groups.Rect.Main
public import Groups.Sparse.Main
public import Groups.Dense.Main
public import Groups.Network.Main
public import Groups.Alphabet.Main
public import Groups.Carry.Main
public import Groups.Weights.Main
public import Groups.Paths.Main
public import Groups.Upper.Main
public import Groups.Final.Main
public import Groups.Closing.Assembly
public import Groups.Closing.First
public import Groups.Closing.Hall
public import Groups.Typical.Main
public import Groups.Balance
public import Groups.Final.Upper

/-!
# The assembly of all the parts

No hypothesis is left: `completionAbelian`, `abelian` and `cyclic` are the statements of `Statement.lean`.
-/

@[expose] public section

namespace Groups

theorem closing : Closing := ClosingProof.closing_of Typ.typicalExists ClosingProof.firstPart ClosingProof.hallPart

theorem results : Results where
  upper := UpperProof.upperCompletion
  closing := closing
  weights := WeightsProof.weights
  freedman := Freed.freedman
  greedy := Grd.stepGreedy
  networks := Network.networks
  dense := Lists.stepDense
  sparse := Lists.stepSparse
  rect := RectProof.stepRect
  alphabet := AlphabetProof.alphabet
  carry := CarryProof.stepCarry
  labels := Labels.stepLabels
  install := Inst.stepInstall
  core := Cor.stepCore
  paths := PathsProof.pathsAbelian
  completion := FinalProof.stepCompletion
  count := FinalProof.stepCount

/-- **Completion, abelian groups.** -/
theorem completionAbelian : TheoremCompletionAbelian := completionAbelian_of results

/-- **Finite abelian groups** whose elements have sum zero. -/
theorem abelian : TheoremAbelian := abelian_of results

/-- **Cyclic groups of odd order.** -/
theorem cyclic : TheoremCyclic := cyclic_of results

/-- The upper bound for every Latin square of positive order. -/
theorem upper : TheoremUpper := UpperCor.theoremUpper

/-- The lower bound for every class of models which has paths. -/
theorem coreLower : CoreLower := coreLower_of results

end Groups
