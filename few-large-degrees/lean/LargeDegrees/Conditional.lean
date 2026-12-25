module

public import LargeDegrees.Skeleton
public import LargeDegrees.Spectral.Discharge
public import LargeDegrees.Reduction.SpectralTail
public import LargeDegrees.CaseB.None
public import LargeDegrees.CaseBMany.Main

@[expose] public section

/-!
# Theorem A of the article from the counting theorem

The six cases of §§ 7 and 8 are theorems (`CaseA`, `CaseB`, `CaseBMany`), as well as the crude bound (lemma 3.2) and the
spectral tail. `ImportedFactorCount` is proved in `Final.lean`.
-/

namespace LargeDegrees

theorem theoremA_of_imported (himp : ImportedFactorCount) : TheoremA :=
  theoremA_of himp crudeUpper spectralTail CaseA.lowerA CaseA.upperA fewB CaseBMany.lowerB CaseBMany.upperB noneB

end LargeDegrees
