module

public import PerfectCovers.Maximum.Skeleton
public import PerfectCovers.Maximum.Reduction
public import PerfectCovers.Maximum.Sequences
public import PerfectCovers.Upper.Estimate
public import PerfectCovers.Binary.Estimate

@[expose] public section

/-! Unconditional results at the admissible orders and the remaining implication. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

theorem maximum_admissible_orders : MaximumAdmissibleOrders :=
  Maximum.first_branch (Maximum.universal upper_bound) (Maximum.example_of_sharp latin_sharp_direct)

theorem admissible_maximizers : AdmissibleMaximizers :=
  Maximum.exact_reduction (Maximum.example_of_sharp latin_sharp_direct)
    forward_stability strict_loss_direct

theorem maximum_of_half (h : HalfStability) : MaximumAllOrders :=
  Maximum.sufficient (Maximum.universal upper_bound) (Maximum.example_of_sharp latin_sharp_direct)
    half_lower no_admissible_two_mod_four h

end

end PerfectCovers
