module

public import Decomp.Final.Main
public import Decomp.Large.Main

@[expose] public section

/-!
# The generalized Johnson graphs, without hypothesis
-/

namespace Decomp

/-- **All generalized Johnson graphs on a large ground set, and their double covers, have an exact Hamilton decomposition.** -/
theorem johnsonTheorem_unconditional : JohnsonTheorem := Large.johnsonTheorem hostCriterion

end Decomp

