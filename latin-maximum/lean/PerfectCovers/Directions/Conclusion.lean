module

public import PerfectCovers.Directions.Packing
public import PerfectCovers.Directions.Unique

@[expose] public section

/-! Refined separation, existence and rounding. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

theorem fine_separation : FineSeparation :=
  Directions.fine_of_estimates fun _ hn _ hw _ he hs =>
    ⟨Directions.unique hw hn he.le hs, Directions.packing_estimate hw hn he.le hs⟩

end

end PerfectCovers
