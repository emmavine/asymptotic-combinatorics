module

public import SpectralFactors.Scale.Variance
public import SpectralFactors.Skeleton

@[expose] public section

/-! Finite statements and the rounded scale for the final power bounds. -/

namespace SpectralFactors.Asymptotic

open Finset Real
open scoped Classical

noncomputable section

/-- The order and the graph are chosen after the integer scale and degree. -/
def FiniteExistence : Prop :=
  ∀ {R d : ℕ}, Scale.Large R d →
    ∀ (V : Type) [Fintype V] [Nonempty V], Even (Fintype.card V) →
    ∀ G : Edges V, Simple G → Regular G d → Expands G univ (Scale.unit R*d/2) →
      ∃ F, Factorization G d F

/-- Only graphs with a nearly bipartite cut need a finite lower estimate. -/
def FiniteLower : Prop :=
  ∀ {R d : ℕ}, Scale.Large R d →
    ∀ (V : Type) [Fintype V] [Nonempty V], Even (Fintype.card V) →
    ∀ G : Edges V, Simple G → Regular G d → Expands G univ (Scale.unit R*d/2) →
      Near G (Scale.unit R) →
        Real.log d - 2 - 100*Scale.unit R*Real.log (Budget.base d) ≤ rate G d

structure Window (d : ℕ) (a b : ℝ) : Prop where
  positive : 1 ≤ d
  large : Scale.Large ⌈(d:ℝ)^a⌉₊ d
  low : (d:ℝ)^(-b) ≤ Scale.unit ⌈(d:ℝ)^a⌉₊
  high : Scale.unit ⌈(d:ℝ)^a⌉₊ ≤ (d:ℝ)^(-a)
  loss : 100*Scale.unit ⌈(d:ℝ)^a⌉₊*log (Budget.base d) ≤ (d:ℝ)^(-(a/2))
end

end SpectralFactors.Asymptotic
