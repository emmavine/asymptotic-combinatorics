module

public import ArrayPermanents.Assembly.Partial
public import ArrayPermanents.Assembly.Endpoint

@[expose] public section

/-! The higher-dimensional formulas from the common off-center estimate. -/

namespace ArrayPermanents.Assembly

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Bundles Caps Multi

variable {d n k q : ℕ} {w : Weights d n} {u : Bundle d n}
  {A : Finset (Bundle d n)} {α ε δ t C R : ℝ}


theorem results (hd : 4 ≤ d) (h : Tails.LocalBound d) :
    StationaryFormula d ∧ PartialHigher d ∧ PartialCorrection d :=
  ⟨stationary (uniform hd h),partials (uniform hd h)⟩

end

end ArrayPermanents.Assembly
