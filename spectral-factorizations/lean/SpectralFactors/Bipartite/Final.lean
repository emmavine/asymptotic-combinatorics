module

public import SpectralFactors.Bipartite.Merge
public import SpectralFactors.Bipartite.Product
public import SpectralFactors.Bipartite.Piece

@[expose] public section

/-! Ordered factorizations obtained from arbitrary families of bipartite pieces. -/

namespace SpectralFactors.Bipartite

open Finset Real
open scoped Classical

noncomputable section

theorem partitionBound : PartitionBound :=
  assemble merge (product_of_pieces pieceBound)

variable {V I : Type} [Fintype V] [Fintype I] [Nonempty I]
    {G : Edges V} {d : ℕ} {r : I → ℕ} {ℱ : Finset (I → Edges V)}

/-- Every distinct partition contributes its own collection of ordered
one-factorizations, without requiring the pieces to have the same size. -/
theorem count_partitions (hs : Simple G) (hd : (∑ i, r i) = d)
    (hf : ∀ F ∈ ℱ, Partition G r F) :
    (ℱ.card : ℝ) * exp ((Fintype.card V : ℝ) * d / 2 *
      (log d - log (Fintype.card I) - 2)) ≤ (col G d : ℝ) :=
  partitionBound hs hd hf

theorem exists_factorization (hs : Simple G) (hd : (∑ i, r i) = d)
    (hf : ∀ F ∈ ℱ, Partition G r F) (hne : ℱ.Nonempty) :
    ∃ T, Factorization G d T :=
  exists_of_bound partitionBound hs hd hf hne

end

end SpectralFactors.Bipartite
