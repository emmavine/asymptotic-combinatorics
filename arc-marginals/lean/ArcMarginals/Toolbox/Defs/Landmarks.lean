import ArcMarginals.Common.Concentration
import ArcMarginals.Common.EdgeIsoperimetry
import ArcMarginals.Common.FiniteProbability
import ArcMarginals.Common.Hypercube
import ArcMarginals.Common.LocalLemma
import ArcMarginals.Toolbox.Basic.Cube
import Mathlib
import Mathlib.Probability.Moments.SubGaussian
import ArcMarginals.Toolbox.Defs.Tools

/-!
# Definitions: landmarks
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Toolbox

open Finset SimpleGraph ArcMarginals

variable {n : ℕ}

/-- Indicator of a set of pieces. -/
def indS {ι : Type} [DecidableEq ι] (A : Finset ι) (x : ι) : ℝ := if x ∈ A then 1 else 0

/-- A square of the skeleton: sources `s₁, s₂`, targets `t₁, t₂`. The physical cycle is
`out s₁, inn t₁, inn t₂, out s₂`. The designated sides `s₁t₁` and `s₂t₂` are landmarks; the two other sides are
`s₁s₂` (exit–exit) and `t₁t₂` (entry–entry). -/
structure SkelSquare (ι : Type) where
  s₁ : ι
  t₁ : ι
  s₂ : ι
  t₂ : ι

end Toolbox
