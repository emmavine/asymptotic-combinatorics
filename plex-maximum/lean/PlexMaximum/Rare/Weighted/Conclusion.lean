module

public import PlexMaximum.Rare.Weighted.Greedy
public import PlexMaximum.Rare.Weighted.Owners
public import PlexMaximum.Rare.Weighted.Logarithms

@[expose] public section

/-! A finite weighted bound for a family of perfect three-partite matchings. -/

namespace PlexMaximum.Rare

namespace Weighted

theorem fixed_matching : FixedMatching := by
  intro m hm w S h p hp
  exact weighted_product hm h hp (pool_ratio hm h hp)

end Weighted

/-- Uniform in the family and the size, with no asymptotic error term. -/
theorem weighted_bound : WeightedBound :=
  Weighted.assemble Weighted.greedy Weighted.fixed_matching

end PlexMaximum.Rare
