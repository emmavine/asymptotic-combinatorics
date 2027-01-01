module

public import SpectralFactors.Statement

@[expose] public section

/-! Partial edge colorings with local control of missing colors. -/

namespace SpectralFactors.Nibble

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] {D : ℕ}

/-- A partial edge coloring of the subgraph, tested in the ambient graph. -/
def Good (G H : Edges V) (b : ℝ) (P : Fin D → Edges V) : Prop :=
  (∀ i, P i ⊆ H ∧ ∀ x, deg (P i) x ≤ 1) ∧
  (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
  (∀ x, ((univ.filter fun i => deg (P i) x = 0).card : ℝ) ≤ b) ∧
  (∀ x i, (((nbr G x).filter fun y => deg (P i) y = 0).card : ℝ) ≤ b)

/-- Count the families of named matchings, including the empty matching
as a possible color class. -/
def count (G H : Edges V) (D : ℕ) (b : ℝ) : ℕ :=
  (univ.filter (Good (D := D) G H b)).card

/-- All sufficiently large degrees, with no bound on the order. -/
def LowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ D : ℕ, d ≤ 2 * D → D ≤ d →
    ∀ (V : Type) [Fintype V] [Nonempty V], ∀ G H : Edges V,
    Simple G → Regular G d → H ⊆ G → Regular H D →
      Real.exp ((Fintype.card V : ℝ) * D / 2 *
        (Real.log D - 2 - (d : ℝ) ^ (-c))) ≤
      (count G H D ((d : ℝ) ^ (-c) * d) : ℝ)

end

end SpectralFactors.Nibble
