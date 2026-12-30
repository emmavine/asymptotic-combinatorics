module

public import PerfectCovers.Upper.Deletion
public import PerfectCovers.Upper.Factors
public import NearTransversals.SteinerEstimates

@[expose] public section

/-! Uniform upper bounds on perfect transversals and perfect triple matchings. -/

namespace PerfectCovers

open Upper

theorem upper_bound : UpperBound :=
  of_steps NearTransversals.refined_estimate latin_deletion steiner_deletion
    latin_transfer steiner_transfer

end PerfectCovers
