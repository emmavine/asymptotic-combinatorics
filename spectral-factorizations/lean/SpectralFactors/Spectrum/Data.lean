module

public import SpectralFactors.Statement

@[expose] public section

/-! The adjacency spectrum in decreasing order, with multiplicities. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {V : Type} [Fintype V]

/-- The real adjacency matrix of the edge set. -/
def adjacency (G : Edges V) : Matrix V V ℝ :=
  Matrix.of fun x y => if y ∈ nbr G x then 1 else 0

/-- The eigenvalue at zero-based index 1 in the decreasing list, with multiplicities. -/
def SecondGap (G : Edges V) (d : ℕ) (u : ℝ) : Prop :=
  ∃ h : (adjacency G).IsHermitian, ∃ hn : 1 < Fintype.card V,
    h.eigenvalues₀ ⟨1, hn⟩ ≤ (1-u)*d

/-- Existence in terms of the second largest adjacency eigenvalue. -/
def EigenExistence : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ∀ (V : Type) [Fintype V] [Nonempty V], Even (Fintype.card V) →
    ∀ G : Edges V, Simple G → Regular G d → SecondGap G d ((d : ℝ) ^ (-a)) →
      ∃ F, Factorization G d F

/-- Uniform count in terms of the second largest adjacency eigenvalue. -/
def EigenCounting : Prop :=
  ∃ a c K : ℝ, 0 < a ∧ 0 < c ∧ 0 < K ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ∀ (V : Type) [Fintype V] [Nonempty V], Even (Fintype.card V) →
    ∀ G : Edges V, Simple G → Regular G d → SecondGap G d ((d : ℝ) ^ (-a)) →
      CountBound G d c K

end

end SpectralFactors
