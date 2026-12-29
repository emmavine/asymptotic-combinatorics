module

public import Decomp.Final.Main
public import Decomp.Graphs.Main

@[expose] public section

/-!
# The odd graphs and the middle levels, without hypothesis
-/

namespace Decomp

/-- **All odd graphs with large `k` have an exact Hamilton decomposition.** -/
theorem oddGraphTheorem_unconditional : ∃ k₀ : ℕ, ∀ k ≥ k₀, HasExactDecomposition (oddGraph k) (k + 1) := Graphs.oddGraphTheorem hostCriterion

/-- **All middle levels graphs with large `k` have an exact Hamilton decomposition.** -/
theorem middleLevelsTheorem_unconditional : ∃ k₀ : ℕ, ∀ k ≥ k₀, HasExactDecomposition (middleLevels k) (k + 1) := Graphs.middleLevelsTheorem hostCriterion

end Decomp
