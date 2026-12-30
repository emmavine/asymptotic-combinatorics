module

public import SteinerMatchings.Local.Conclusion
public import SteinerMatchings.Sectors.Boundary
public import SteinerMatchings.Signs.Conclusion
public import SteinerMatchings.Saturation.Conclusion
public import SteinerMatchings.Assembly.Scoring

@[expose] public section

/-! Enumeration and existence for Steiner systems of codimension one. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- Uniform asymptotic enumeration with bounded forbidden set and at
least three additional uncovered points. -/
theorem three_free (d : ℕ) (hd : 4 ≤ d) : ThreeFree d :=
  three_free_of_sectors d hd (Sectors.broad hd (Local.estimates d hd))

/-- Uniform two-sided bounds with two uncovered points. -/
theorem two_free (d : ℕ) (hd : 4 ≤ d) : TwoFree d :=
  two_free_of_sectors d hd
    (Sectors.boundary hd (Local.estimates d hd) (Saturation.saturation d hd)) (phase_gap d hd)

/-- A large matching in every sufficiently large system of codimension one. -/
theorem large_matching (d : ℕ) (hd : 4 ≤ d) : LargeMatching d :=
  large_matching_of_estimates d hd (three_free d hd) (two_free d hd)

end

end SteinerMatchings
