module

public import BoundedDegree.Main
public import MixedDegree.Skeleton
public import MixedDegree.Blocks.Moment

@[expose] public section

/-!
# Lemma M and the intermediate form, with no hypothesis
-/

namespace MixedDegree

/-- **Lemma M.** -/
theorem mixedSecondMoment : MixedSecondMoment := Blocks.mixedSecondMoment

/-- The intermediate form. -/
theorem theoremC : TheoremC := theoremC_of mixedSecondMoment BoundedDegree.localEstimate

end MixedDegree
