module

public import LatinPlexes.Mean.Transfer
public import LatinPlexes.Partial.Conclusion
public import LatinPlexes.Stationary.Conclusion
public import LatinPlexes.SliceLimit.Conclusion
public import LatinPlexes.Lifts.Conclusion
public import LatinPlexes.Deficits.Limit

@[expose] public section

/-! Uniform counting results for full and partial plexes. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- Repeated copies over a single missing letter do not affect the leading term. -/
theorem unweight : Unweight := Deficits.remove_weights Lifts.exact_lifts SliceLimit.bound

/-- Uniform asymptotics over all Latin squares at every fixed positive deficit. -/
theorem partial_estimate : PartialEstimate :=
  Assembly.partial_result Mean.transfer unweight Partial.partial_input

/-- The deletion of a marked cell bounds the number at full size. -/
theorem universal_upper : UniversalUpper :=
  Upper.upper (Upper.near_of_partial partial_estimate)

/-- A full-size asymptotic for every finite group and every fixed even index. -/
theorem group_estimate : GroupEstimate :=
  Assembly.group_result Mean.transfer unweight StationaryResults.group_input

/-- Abelian tables attain the upper bound asymptotically at even index. -/
theorem abelian_sharp : AbelianSharp := Upper.sharp group_estimate

/-- Every sufficiently large order admits all but one of the requested cells. -/
theorem one_short : OneShort := Upper.one_short (Upper.near_of_partial partial_estimate)

end

end LatinPlexes
