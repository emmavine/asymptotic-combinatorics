module

public import SpectralFactors.Graph.Incidences

@[expose] public section

/-! Bipartite pieces, perfect matchings and ordered factorizations. -/

namespace SpectralFactors.Bipartite

open Finset Real
open scoped Classical

noncomputable section

variable {V I : Type}

/-- A spanning regular graph all of whose edges cross one cut. -/
def Piece (G : Edges V) (r : ℕ) : Prop :=
  Regular G r ∧ ∃ A : Finset V, cut G A = G

/-- An indexed partition of the edges into bipartite regular pieces. -/
def Partition (G : Edges V) (r : I → ℕ) (F : I → Edges V) : Prop :=
  (∀ i, F i ⊆ G ∧ Piece (F i) (r i)) ∧ ∀ e ∈ G, ∃! i, e ∈ F i

/-- Only the vertices in the specified set need to be covered. -/
def MatchingOn : Prop :=
  ∀ {V : Type} {G : Edges V} {U : Finset V} {r : ℕ},
    Simple G → Carried G U → (∃ A : Finset V, cut G A = G) → 0 < r →
    (∀ x ∈ U, deg G x = r) → ∃ H ⊆ G, ∀ x ∈ U, deg H x = 1

/-- A single piece, including the case of degree zero. -/
def PieceBound : Prop :=
  ∀ {V : Type} [Fintype V] {G : Edges V} {r : ℕ}, Simple G → Piece G r →
    exp ((Fintype.card V : ℝ) * r / 2 * (log r - 2)) ≤ (col G r : ℝ)

/-- The palettes are determined by the prescribed degrees. The count keeps
every distinct partition, even if some of the pieces are empty. -/
def PartitionBound : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] [Nonempty I]
    {G : Edges V} {d : ℕ} {r : I → ℕ} {ℱ : Finset (I → Edges V)},
    Simple G → (∑ i, r i) = d → (∀ F ∈ ℱ, Partition G r F) →
      (ℱ.card : ℝ) * exp ((Fintype.card V : ℝ) * d / 2 *
        (log d - log (Fintype.card I) - 2)) ≤ (col G d : ℝ)

end

end SpectralFactors.Bipartite
