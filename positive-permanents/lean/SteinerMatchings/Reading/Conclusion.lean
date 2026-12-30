module

public import SteinerMatchings.Reading
public import SteinerMatchings.Reading.Initial
public import SteinerMatchings.Reading.Bounds

@[expose] public section

/-! The uniform upper bound and the exact reading on the axis. -/

namespace SteinerMatchings.Reading

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The extra defect at a deleted point pays for each singleton that disappears. -/
theorem word_bound : Sectors.WordBound := word_bound_of transfer full_bound

/-- Power of the axial form, with no energy or size restriction on the direction. -/
theorem axis_value : Sectors.AxisValue := axial_read

end

end SteinerMatchings.Reading
