module

public import SteinerMaxima.Geometry.Conclusion
public import SteinerMaxima.Rigid.Conclusion
public import SteinerMaxima.Profiles.Conclusion
public import SteinerMaxima.Kernels.Conclusion
public import SteinerMaxima.Assembly.Conclusion
public import SteinerMaxima.Limit.Sectors
public import SteinerMaxima.Skeleton

@[expose] public section

/-! The Steiner systems with the most parallel classes. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The uniform stationary expansion, with up to eight specified deletions. -/
theorem main_sum : MainSum :=
  assemble (Limit.sectors kernelExpansion)

/-- The three geometries are rigid maximizers at all sufficiently large admissible orders. -/
theorem maxima : UniformMaxima := by
  obtain ⟨deletions,estimates,saturation⟩ := consequences main_sum
  exact sufficient models estimates saturation reconstruction (gap_of_deletions deletions)

/-- Part (i), affine orders. -/
theorem affine_triples : AffineTriples :=
  (separate_families maxima).1

/-- Part (i), projective orders. -/
theorem projective_triples : ProjectiveTriples :=
  (separate_families maxima).2.1

/-- Part (ii), binary affine planes. -/
theorem affine_quadruples : AffineQuadruples :=
  (separate_families maxima).2.2

end

end SteinerMaxima
