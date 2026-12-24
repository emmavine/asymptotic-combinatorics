module

public import GrayFine.Assembly
public import GrayFine.Gluing.Main

/-!
# The main theorem

The fourteen steps of `GrayFine.Skeleton` are proved; this file puts them together.
-/

@[expose] public section

namespace GrayFine

/-- The logarithm of the number of Hamilton cycles of the cube, divided by the number of vertices. -/
theorem mainTheorem : Statement.MainTheorem := main_of_gluing Glue.gluing

/-- The root of the number of Hamilton cycles of the cube is `n / e + O(n ^ (-1/10))`. -/
theorem rootEstimate : Statement.RootEstimate := root_of_gluing Glue.gluing

end GrayFine
