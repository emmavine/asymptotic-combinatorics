module

public import ArcMarginals.Common.Concentration
public import ArcMarginals.Common.EdgeIsoperimetry
public import ArcMarginals.Common.FiniteProbability
public import ArcMarginals.Common.Hypercube
public import ArcMarginals.Common.LocalLemma
public import ArcMarginals.Toolbox.Basic.Cube
public import Mathlib
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-!
# Definitions: tools
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Toolbox

open Finset SimpleGraph ArcMarginals

variable {n : ℕ}

/-! ## Dispersion and diffusion -/

/-- Power of a transition matrix, applied to a function: `(P^j f)(u)`. -/
def iterP {α : Type*} [Fintype α] (P : α → α → ℝ) : ℕ → (α → ℝ) → α → ℝ
  | 0, f => f
  | j + 1, f => fun u => ∑ v, P u v * iterP P j f v

/-- The walk `P_{uv} = Y_{uv} / r_u` of a weight. -/
noncomputable def walkOf {α : Type*} [Fintype α] (Y : Sym2 α → ℝ) (u v : α) : ℝ :=
  Y s(u, v) / wdeg Y u

/-- (cut criterion), for a finite bipartite graph. -/
def ToolFlow : Prop :=
  ∀ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (E : Finset (Sym2 α)) (left : α → Prop)
    (cap : Sym2 α → ℝ) (d : α → ℝ), (∀ u v, s(u, v) ∈ E → (left u ↔ ¬ left v)) →
    IsWeight E cap → (∀ v, 0 ≤ d v) →
    (Finset.sum univ (fun v => (by classical exact if left v then d v else 0 : ℝ)) =
      Finset.sum univ (fun v => (by classical exact if left v then 0 else d v : ℝ))) →
    ((∃ W, IsWeight E W ∧ (∀ e, W e ≤ cap e) ∧ ∀ v, wdeg W v = d v) ↔
      ∀ I : Finset α, ∑ v ∈ I, d v - (∑ v, d v) / 2 ≤ massIn cap I)

end Toolbox
