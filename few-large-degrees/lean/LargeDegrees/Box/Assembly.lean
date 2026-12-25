module

public import LargeDegrees.Box.Loc

@[expose] public section

/-!
# Assembly of the box integral: only proposition B remains as a hypothesis
-/

namespace LargeDegrees.Box

theorem imported_of_propB (hB : PropB) : LargeDegrees.ImportedFactorCount :=
  imported_of locBox repBox hB xiBound

end LargeDegrees.Box
