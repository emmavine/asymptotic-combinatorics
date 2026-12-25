module

public import BoundedDegree.Blocks.Moment
public import BoundedDegree.Assembled

@[expose] public section

/-!
# The block estimate
-/

namespace BoundedDegree

/-- The second moment bound of a block holds. -/
theorem blockEstimate : BlockEstimate :=
  blockEstimate_of_secondMoment Blocks.blockSecondMoment

/-- Theorem A from the two remaining hypotheses. -/
theorem theoremA_of_two (hR : RegularCount) (hL : LocalEstimate) : TheoremA :=
  theoremA_of_three hR Blocks.blockSecondMoment hL


end BoundedDegree
