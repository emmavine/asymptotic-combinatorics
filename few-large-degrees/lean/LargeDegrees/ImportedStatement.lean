module

public import LargeDegrees.Statement
public import LargeDegrees.Spectral.Defs
public import BoundedDegree.Defs

@[expose] public section

/-!
# The counting theorem for `d`-factors of hosts of small spectral norm

The article imported Theorem 3.1 of Isaev, McKay, Southwell and Zhukovskii (arXiv:2309.00190v2) through its Lemma 4.1.
What the proof of theorem A needs is `ImportedFactorCount`: for hosts of small spectral norm and degrees `d`, `s - d`
at least `N / ω(N)`, the number of `d`-factors is `(1 + o(1/ω(N))) B(s, d)`. The name is kept from the time when it was a
hypothesis; it is now proved (`Final.lean`), without any condition on codegrees. `SpecBound` is that of
`Spectral/Defs.lean` (`|xᵀAx| ≤ r |x|²` for `∑ x = 0`).
-/

namespace LargeDegrees

open Finset BoundedDegree Spectral

/-- **The counting theorem**, in the form used for theorem A. -/
def ImportedFactorCount : Prop :=
  ∀ ω : ℕ → ℝ, SlowFunction ω → ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s d : ℕ,
    s ≤ N - 1 → Even (N * s) → Even (N * d) →
    (N : ℝ) / ω N ≤ d → (N : ℝ) / ω N ≤ (s : ℝ) - d →
    ∀ H ∈ regs N s, SpecBound H (specT N) →
      |(Zf H d : ℝ) / Bf N s d - 1| ≤ ε / ω N

end LargeDegrees
