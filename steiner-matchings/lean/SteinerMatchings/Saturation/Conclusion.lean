module

public import SteinerMatchings.Saturation.Transfer

@[expose] public section

/-! A uniform bound on the boundary charge and quantitative rigidity at saturation. -/

namespace SteinerMatchings.Saturation

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- For every fixed block size, near-maximal real charge gives the phase conditions
with a threshold independent of the system, peak and number of blocks. -/
theorem saturation (d : ℕ) (hd : 4 ≤ d) : Directions.Saturation d :=
  saturation_of hd (cost_step d) (power_step d)

end

end SteinerMatchings.Saturation
