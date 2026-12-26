module

public import Superposition.MainNormal
public import Superposition.Conc.Final
public import Superposition.VarU.Final

/-!
# The theorem, without hypothesis
-/

@[expose] public section

namespace Superposition

/-- **The normal law**, uniformly in the two squares. -/
theorem theoremNormal : TheoremNormal := normal_of_steps centred fourthMoment concentration varConc

/-- **Mean, variance and normal law** of the number of pairs in the superposition of two Latin squares. -/
theorem mainTheorem : MainTheorem := ⟨theoremMean, theoremVariance, theoremNormal⟩

end Superposition
