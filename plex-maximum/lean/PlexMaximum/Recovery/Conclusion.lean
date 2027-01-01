module

public import PlexMaximum.Copies.Conclusion
public import PlexMaximum.Recovery.Estimate

@[expose] public section

/-! Full plexes and the stationary directions of the original square. -/

namespace PlexMaximum

open NearTransversals Finset
open scoped Classical

noncomputable section

/-- A uniform expansion at every fixed positive degree. The cutoff may be arbitrarily
small. The error is additive, including when the terms cancel. -/
theorem power_formula {r : ℕ} (hr : 1 ≤ r) : PowerFormula r :=
  Recovery.power_of_copy hr (Copies.copy_formula hr)

end

end PlexMaximum
