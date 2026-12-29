module

public import Decomp.Reserve.Main
public import Decomp.Final.Assembly

@[expose] public section

/-!
# The criterion

`hostCriterion : HostCriterion`, without any hypothesis.
-/

namespace Decomp

/-- **The general criterion** (existence, polynomial degree). -/
theorem hostCriterion : HostCriterion := Final.hostCriterion_of_reserve Reserve.reserveTheorem

end Decomp
