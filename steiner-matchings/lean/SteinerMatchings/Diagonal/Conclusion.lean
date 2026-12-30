module

public import SteinerMatchings.Diagonal
public import SteinerMatchings.Diagonal.Transform
public import SteinerMatchings.Diagonal.Uniform

@[expose] public section

/-! The diagonal pair contribution has the required signed phase. -/

namespace SteinerMatchings.Diagonal

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The order and defect budget precede the choice of direction. -/
theorem asymptotic : Asymptotic := asymptotic_of transform uniform

end

end SteinerMatchings.Diagonal
