module

public import Marginals.Factor.Checks
public import Marginals.Factor.Separation
public import Marginals.Factor.Draw
public import Marginals.Factor.Potential
public import Marginals.Factor.Value
public import Marginals.Factor.Absorption
public import Marginals.Factor.Constants

@[expose] public section

/-!
# Exact marginals of random one-factorizations of `K_N`: the theorem, without hypothesis

`factorMainTheorem : FactorMainTheorem`; `factorization_marginals_interior` is the same statement with its definitions unfolded.
It depends on Mathlib only.
-/

namespace Marginals.Factor
open Finset Marginals.Full

theorem factorMainTheorem : FactorMainTheorem :=
  main_of_steps duality blocks shiftedWeight draw lineStep codegreeStep potentialStart potentialGood valueStep valueRange
    endDegrees absorption constants

/-- **The interior region for one-factorizations.** For every `c > 0` there are `κ > 0` and `N₀` such that, for `N ≥ N₀` even,
every real weight `w` on the pairs (edge of `K_N`, colour), with `N - 1` colours, of sum `1` at each edge and of sum `1` at each
(vertex, colour), and with `c / N ≤ w ≤ κ / log N`, is exactly the array of probabilities `P(C e = j)` of a random
one-factorization `C` of `K_N`. -/
theorem factorization_marginals_interior (c : ℝ) (hc : 0 < c) : ∃ κ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∀ w : Edge N → Fin (N - 1) → ℝ, (∀ e, ∑ j, w e j = 1) → (∀ v j, ∑ e with v ∈ e.1, w e j = 1) →
      (∀ e j, c / N ≤ w e j) → (∀ e j, w e j ≤ κ / Real.log N) →
      ∃ p : OneFactorization N → ℝ, (∀ C, 0 ≤ p C) ∧ ∑ C, p C = 1 ∧ ∀ e j, ∑ C with C.1 e = j, p C = w e j :=
  interior_of_main factorMainTheorem c hc

end Marginals.Factor
