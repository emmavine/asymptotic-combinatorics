module

public import Marginals.Full.Draw
public import Marginals.Full.Lines
public import Marginals.Full.Codegree
public import Marginals.Full.Constants
public import Marginals.Full.Separation
public import Marginals.Full.Value

@[expose] public section

/-!
# Exact marginals of random Latin squares: the theorem, without hypothesis

`mainTheorem : MainTheorem`, `powerTheorem : PowerTheorem`, `boundedTheorem : BoundedTheorem`; the statements are in
`Statement.lean`, and the first one is repeated here in full.
-/

namespace Marginals.Full
open Finset

theorem mainTheorem : MainTheorem :=
  main_of_steps duality order draw rowStep colStep codegreeStep potentialStart potentialGood valueStep valueRange
    completion constants

theorem powerTheorem : PowerTheorem := power_of_main mainTheorem

theorem boundedTheorem : BoundedTheorem := bounded_of_main mainTheorem

/-- The main theorem with the definitions of `Tristochastic` and `Realizable` unfolded: for every `c > 0` there is `κ > 0` such
that, for `n` large, every `n × n × n` array with line sums `1` and entries between `c / n` and `κ / log n` is exactly the array
of probabilities `P(L i j = k)` of a random Latin square. -/
theorem latin_marginals_interior (c : ℝ) (hc : 0 < c) : ∃ κ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ w : Fin n → Fin n → Fin n → ℝ,
      (∀ i j, ∑ k, w i j k = 1) → (∀ i k, ∑ j, w i j k = 1) → (∀ j k, ∑ i, w i j k = 1) →
      (∀ i j k, c / n ≤ w i j k) → (∀ i j k, w i j k ≤ κ / Real.log n) →
      ∃ p : LatinSquare n → ℝ, (∀ L, 0 ≤ p L) ∧ ∑ L, p L = 1 ∧ ∀ i j k, ∑ L with L.1 i j = k, p L = w i j k := by
  obtain ⟨κ, hκ, n₀, h⟩ := mainTheorem c hc
  exact ⟨κ, hκ, n₀, fun n hn w h1 h2 h3 hl hu => h n hn w ⟨h1, h2, h3⟩ hl hu⟩

end Marginals.Full
