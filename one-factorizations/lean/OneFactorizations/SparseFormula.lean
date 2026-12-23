module

public import OneFactorizations.Defs

@[expose] public section

/-!
# The sparse enumeration formula, as an intermediate statement

This is not an assumption of the main theorem: it is derived from `RegularGraphs.LiebenauWormald` in
`RegularGraphs/Enumeration.lean`.
-/

namespace OneFactorizations

open Filter
open scoped Classical Topology

noncomputable section

/-- The number of `k`-regular graphs on `N = 2n` vertices for `1 ≤ k` and `k^3 = o(N)`
(the regular case of McKay and Wormald, Combinatorica 11 (1991)). -/
def McKayWormald : Prop :=
  ∀ k : ℕ → ℕ, (∀ᶠ n in atTop, 1 ≤ k n) →
    Tendsto (fun n => ((k n : ℝ) ^ 3) / (2 * n)) atTop (𝓝 0) →
    Tendsto (fun n =>
      ((regs (2 * n) (k n)).card : ℝ) /
        (((2 * n * k n - 1).doubleFactorial : ℝ) / ((k n).factorial : ℝ) ^ (2 * n) *
          Real.exp (-(((k n : ℝ) ^ 2 - 1) / 4)))) atTop (𝓝 1)

end

end OneFactorizations
