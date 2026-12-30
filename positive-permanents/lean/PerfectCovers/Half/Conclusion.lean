module

public import PerfectCovers.Half.Gather
public import PerfectCovers.Half.Transfer
public import PerfectCovers.Rounding.Estimate
public import PerfectCovers.LocalLaw.Conclusion
public import PerfectCovers.Rigidity.Estimate
public import PerfectCovers.Labels.Conclusion
public import PerfectCovers.Full.Formula
public import PerfectCovers.Directions.Conclusion
public import PerfectCovers.Maximum.Branches

@[expose] public section

/-! Stability above one half and the two asymptotic values of the maximum. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The gap above one half is positive and fixed before the order tends to infinity. -/
theorem half_stability : HalfStability :=
  Half.of_inputs Half.gather Half.transfer full_formula fine_separation Half.rounding
    Half.reconstruction Half.local_law defect_rigidity

/-- All orders, including the ones that are twice an odd number. -/
theorem maximum_all_orders : MaximumAllOrders := maximum_of_half half_stability

end

end PerfectCovers
