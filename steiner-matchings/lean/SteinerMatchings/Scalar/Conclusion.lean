module

public import SteinerMatchings.Scalar
public import SteinerMatchings.Scalar.Uniform
public import SteinerMatchings.Scalar.Fixed

@[expose] public section

/-! The same fraction works in the uniform and fixed-index estimates. -/

namespace SteinerMatchings.Scalar

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The order threshold in the second assertion is independent of the excess index. -/
theorem parameters : Parameters := parameters_of selection majorant adjustment

end

end SteinerMatchings.Scalar
