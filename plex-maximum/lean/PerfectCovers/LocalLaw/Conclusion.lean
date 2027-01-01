module

public import PerfectCovers.LocalLaw.Control
public import PerfectCovers.LocalLaw.Replacement

@[expose] public section

/-! The finite local law with a cutoff chosen independently of the size of the exceptional set. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Half

theorem local_law : LocalLaw := Local.sufficient Local.factorization Local.control Local.replacement

end Half

end

end PerfectCovers
