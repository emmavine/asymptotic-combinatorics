module

public import Schedules.Prop12
public import Schedules.LotF

/-!
# Theorem 1, without hypothesis
-/

@[expose] public section


namespace Schedules

theorem theoremNormal : TheoremNormal := theoremNormal_of_proposition12 proposition12

end Schedules
