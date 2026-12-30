module

public import RainbowMatchings.Tail.Conclusion
public import RainbowMatchings.Assembly.Final
public import RainbowMatchings.Local.Results

@[expose] public section

/-! Counting perfect rainbow matchings in every one-factorization. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The uniform leading term follows already from the first recurrence. -/
theorem leading : Leading :=
  leading_of_estimates Tail.global_estimate (assemble false local_leading)

/-- The first correction counts alternating cycles on four distinct vertices. -/
theorem corrected : Corrected :=
  corrected_of_estimates Tail.global_estimate (assemble true local_corrected)

end

end RainbowMatchings
