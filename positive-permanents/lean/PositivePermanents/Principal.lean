module

public import PositivePermanents.Three.Conclusion
public import PositivePermanents.Higher.Conclusion
public import PositivePermanents.Gram.Card
public import PositivePermanents.Bounded.Conclusion
public import PositivePermanents.Blocks.Conclusion
public import PositivePermanents.Applications.Parity

@[expose] public section

/-! Positivity, the upper bound without parity restrictions and the centered estimate. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d : ℕ}

theorem expansion (hd : 3 ≤ d) : Sectors.Uniform d := by
  rcases eq_or_lt_of_le hd with rfl | h
  · exact Three.uniform
  · exact Higher.uniform h

theorem spectral (hd : 3 ≤ d) : Spectral d := Sectors.spectral (expansion hd)

theorem bounded (hd : 3 ≤ d) : Bounded d :=
  Bounded.bounded hd (Sectors.accurate (by omega) (expansion hd))
    (Gram.few (by omega)) (Blocks.lawPositive hd)

theorem diffuse (hd : 3 ≤ d) : Diffuse d := Applications.diffuse (bounded hd)

theorem dyadic_lower (hd : 3 ≤ d) : DyadicLower d :=
  Applications.dyadic (by omega) (bounded hd)

end

end PositivePermanents
