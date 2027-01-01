module

public import SpectralFactors.Skeleton

@[expose] public section

/-! An upper estimate for ordered one-factorizations. -/

namespace SpectralFactors.Upper

open Finset Real
open scoped Classical

noncomputable section

/-- Exact sum in the exponent, with a term for each residual degree. -/
def cost (d : ℕ) : ℝ :=
  ∑ r ∈ range d, log (r + 1).factorial / ((r : ℝ) + 1)

/-- The finite estimate is also valid when there are no factorizations. -/
def Exact : Prop :=
  ∀ (V : Type) [Fintype V] (G : Edges V) (d : ℕ), Simple G → Regular G d →
    (col G d : ℝ) ≤ exp ((Fintype.card V : ℝ) / 2 * cost d)

/-- An absolute error, with no spectral restriction. -/
def Universal : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ d₀ : ℕ, UpperStep c K d₀

end

end SpectralFactors.Upper
