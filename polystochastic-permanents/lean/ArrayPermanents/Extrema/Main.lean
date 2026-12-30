module

public import ArrayPermanents.Extrema.Maxima
public import ArrayPermanents.Extrema.Stability
public import ArrayPermanents.Extrema.Gap

@[expose] public section

/-! Consequences of the stationary formula for the extremal problem. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}


theorem three (hs : StationaryFormula 3) : HalfStability ∧ IntegralityGap :=
  ⟨half_stability hs,integrality_gap (maximum_limit (by decide) hs)⟩

theorem extremal (hd : 3 ≤ d) (hs : StationaryFormula d) (ht : TwoCells d) :
    HalfConstruction d ∧ MaximumLimit d ∧ ExactReduction d :=
  ⟨half_construction (by omega) hs,maximum_limit hd hs,exact_reduction hd hs ht⟩

end

end ArrayPermanents.Extrema
