module

public import HamRows.Reveal.Tails

/-!
# Proposition 4.1 and Corollary 4.2, without hypothesis
-/

@[expose] public section

namespace HamRows.Reveal

/-- **Proposition 4.1.** -/
theorem joint : Joint := stepJoint revealHam regularReveal forbiddenReveal coincideReveal

/-- **Corollary 4.2.** -/
theorem tails : Tails := stepTails joint

end HamRows.Reveal
