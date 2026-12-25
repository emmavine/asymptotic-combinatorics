module

public import LargeDegrees.Hypotheses
public import LargeDegrees.Spectral.Main

@[expose] public section

/-!
# `SpectralUpper` and `CrudeUpper` (lemmas 3.1 and 3.2) are theorems
-/

namespace LargeDegrees

open BoundedDegree Spectral

theorem spectralUpper : SpectralUpper := by
  intro N s d r hN H hH hr0 hrs hr hd1 hds _ hk
  exact spectral_upper_of_bound hN (mem_regs.1 hH) hd1 hds hr0 hr hrs hk

theorem crudeUpper : CrudeUpper := by
  intro N s d H hH hsN hd1 hds _
  exact crude_upper' (by omega) (mem_regs.1 hH) hd1 hds

end LargeDegrees
