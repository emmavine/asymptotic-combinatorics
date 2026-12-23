module

public import ArcMarginals.Toolbox.CubePoincare

@[expose] public section

/-!
# Poincaré inequality by relays
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Toolbox.Proofs

open Finset SimpleGraph ArcMarginals

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Paths and Cauchy-Schwarz -/

lemma sqDiff_nonneg (g : α → ℝ) (e : Sym2 α) : 0 ≤ sqDiff g e := by
  induction e using Sym2.ind with | h u v => exact sq_nonneg _

end Toolbox.Proofs
