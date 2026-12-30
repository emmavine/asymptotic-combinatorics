module

public import RainbowMatchings.Coefficients

@[expose] public section

/-! A finite initial segment of the logarithmic derivative and its remainder. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Orders

/-- No power series are needed for the local estimates. -/
def LocalInput (h : ℕ) : Prop :=
  ∃ d : ℕ, 16 ≤ d ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ (s : Fin n) (χ : Coloring n), Factorization s χ →
      ∃ a : ℕ → ℝ, a 0 = 0 ∧ b s χ 0 = 1 ∧
        (∀ j ≤ n/d, |b s χ j| ≤ C * (1/16:ℝ)^j) ∧
        (∀ i ≤ 4*h+1, |a i| ≤ C / (n:ℝ)^((i+2)/4)) ∧
        (∀ j ≤ 4*h+1, ((j:ℝ)+1) * b s χ (j+1) =
          ∑ i ∈ range (j+1), a i * b s χ (j-i)) ∧
        ∀ j ≤ n/d, |((j:ℝ)+1) * b s χ (j+1) -
          ∑ i ∈ range (4*h+2), a i * back (b s χ) i j| ≤
          C * (1/16:ℝ)^j / (n:ℝ)^(h+1)

end Orders

end

end RainbowMatchings
