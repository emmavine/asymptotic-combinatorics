module

public import NearTransversals.ChoiceParameters
public import NearTransversals.Separation
public import NearTransversals.Localization
public import NearTransversals.Extraction

@[expose] public section

/-! Unconditional estimates for partial transversals and weighted partial permanents. -/

namespace NearTransversals

open Finset
open scoped BigOperators Classical

noncomputable section

theorem weighted_estimate (sizes : ℕ → ℕ → Prop) : WeightedEstimate sizes := by
  obtain ⟨s,p,h⟩ := compatible_parameters
  have hc := constant_sector h.fits h.main
  have hm := mixed_sector h.fits h.mixed
  exact weighted_after_localization p (separation p) (test_evaluation sizes p)
    (fun n hn w hw k hk _ => hc n hn w hw k hk trivial)
    (fun n hn w hw k hk _ => hm n hn w hw k hk trivial)

/-- The near-transversal estimate, uniform over Latin squares. -/
theorem near_estimate : NearEstimate :=
  near_of_weighted (weighted_estimate NearSize)

/-- Every sufficiently large Latin square admits a near-transversal. -/
theorem near_existence : NearExistence :=
  existence_of_near near_estimate

/-- All sizes below the order, with the same threshold and relative error constant. -/
theorem latin_estimate : LatinEstimate :=
  latin_of_weighted (weighted_estimate AllSizes)

theorem weighted_all_sizes : WeightedEstimate AllSizes :=
  weighted_estimate AllSizes

end

end NearTransversals
