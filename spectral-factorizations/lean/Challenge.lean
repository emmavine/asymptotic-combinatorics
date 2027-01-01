module

public import Mathlib

@[expose] public section

/-!
# One-factorizations under a one-sided spectral gap

The six statements below use Mathlib alone. Each placeholder marks a theorem
whose proof is supplied, under the same name, through the Solution module.
The graph has positive even order. The degree threshold is chosen before
the vertex type. The logarithm is natural, and the factors are numbered.
-/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- An edge set. Each edge of a simple graph consists of its two endpoints. -/
abbrev Edges (V : Type) := Finset (Finset V)

variable {V : Type}

/-- There are no loops, repeated edges or hyperedges. -/
def Simple (G : Edges V) : Prop := ∀ e ∈ G, e.card = 2

def starAt (G : Edges V) (x : V) : Edges V := G.filter (x ∈ ·)

def deg (G : Edges V) (x : V) : ℕ := (starAt G x).card

def Regular (G : Edges V) (d : ℕ) : Prop := ∀ x : V, deg G x = d

def cut (G : Edges V) (S : Finset V) : Edges V :=
  G.filter fun e => (e ∩ S).card = 1

/-- Edge expansion within a vertex set, in units of edges per vertex. -/
def Expands (G : Edges V) (U : Finset V) (b : ℝ) : Prop :=
  ∀ S ⊆ U, b * (min S.card (U \ S).card : ℕ) ≤ (cut G S).card

/-- A factorization has named colors. Each edge has one color and each vertex
is covered once in each color. -/
def Factorization (G : Edges V) (d : ℕ) (F : Fin d → Edges V) : Prop :=
  (∀ i, F i ⊆ G ∧ Regular (F i) 1) ∧ ∀ e ∈ G, ∃! i, e ∈ F i

variable [Fintype V]

def nbr (G : Edges V) (x : V) : Finset V :=
  univ.filter fun y => ({x, y} : Finset V) ∈ G

/-- Rayleigh's inequality on the orthogonal complement of the constant vector.
For a regular graph this bounds the second largest signed adjacency eigenvalue.
The least eigenvalue is unrestricted. -/
def UpperGap (G : Edges V) (d : ℕ) (u : ℝ) : Prop :=
  ∀ f : V → ℝ, (∑ x, f x) = 0 →
    (∑ x, ∑ y ∈ nbr G x, f x * f y) ≤ (1 - u) * d * ∑ x, (f x) ^ 2

/-- The number of ordered one-factorizations. -/
def col (G : Edges V) (d : ℕ) : ℕ :=
  (univ.filter (Factorization G d)).card

/-- The logarithmic estimate per edge, with absolute error bound. -/
def CountBound (G : Edges V) (d : ℕ) (c K : ℝ) : Prop :=
  0 < col G d ∧
  |Real.log (col G d) / ((Fintype.card V : ℝ) * d / 2) - (Real.log d - 2)| ≤
    K * (d : ℝ) ^ (-c)

/-- Existence under an upper bound on the second eigenvalue alone. -/
def Existence : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ∀ (V : Type) [Fintype V] [Nonempty V], Even (Fintype.card V) →
    ∀ G : Edges V, Simple G → Regular G d → UpperGap G d ((d : ℝ) ^ (-a)) →
      ∃ F, Factorization G d F

/-- The uniform estimate under the signed spectral hypothesis.
The threshold precedes the choice of the order and of the graph. -/
def Counting : Prop :=
  ∃ a c K : ℝ, 0 < a ∧ 0 < c ∧ 0 < K ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ∀ (V : Type) [Fintype V] [Nonempty V], Even (Fintype.card V) →
    ∀ G : Edges V, Simple G → Regular G d → UpperGap G d ((d : ℝ) ^ (-a)) →
      CountBound G d c K

/-- A sufficient condition stated directly for edge boundaries. -/
def BoundaryCounting : Prop :=
  ∃ a c K : ℝ, 0 < a ∧ 0 < c ∧ 0 < K ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ∀ (V : Type) [Fintype V] [Nonempty V], Even (Fintype.card V) →
    ∀ G : Edges V, Simple G → Regular G d →
      Expands G univ ((d : ℝ) ^ (-a) * d / 2) → CountBound G d c K

/-- Existence by edge expansion, with no counting hypothesis. -/
def BoundaryExistence : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ∀ (V : Type) [Fintype V] [Nonempty V], Even (Fintype.card V) →
    ∀ G : Edges V, Simple G → Regular G d → Expands G univ ((d : ℝ) ^ (-a) * d / 2) →
      ∃ F, Factorization G d F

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

/-! Theorem 1.1 and Theorem 1.2. The second eigenvalue is ordered by value. -/

theorem eigen_existence : EigenExistence := by sorry

theorem eigen_counting : EigenCounting := by sorry

/-! Theorem 1.3. Edge expansion suffices in both statements. -/

theorem boundary_existence : BoundaryExistence := by sorry

theorem boundary_counting : BoundaryCounting := by sorry

/-! The same results under the Rayleigh inequality on zero-sum vectors. -/

theorem existence : Existence := by sorry

theorem counting : Counting := by sorry

end

end SpectralFactors
