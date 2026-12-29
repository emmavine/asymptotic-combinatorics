module

public import ArcMarginals.Common.Concentration
public import ArcMarginals.Common.EdgeIsoperimetry
public import ArcMarginals.Common.FiniteProbability
public import ArcMarginals.Common.Hypercube
public import ArcMarginals.Common.LocalLemma
public import ArcMarginals.Toolbox.Basic.Cube
public import Mathlib
public import Mathlib.Probability.Moments.SubGaussian
public import ArcMarginals.Toolbox.Defs.Tools

@[expose] public section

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
