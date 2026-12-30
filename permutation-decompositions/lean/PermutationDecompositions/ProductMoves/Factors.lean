module

public import PermutationDecompositions.Data
public import Decomp.Finish.Konig

@[expose] public section

/-! Regular neighborhoods as a family of perfect matchings between two copies. -/

namespace PermutationDecompositions.ProductMoves

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ}

structure Factor (G : SimpleGraph V) (d : ℕ) where
  step : Fin d → Equiv.Perm V
  adjacent : ∀ a x, G.Adj x (step a x)
  all : ∀ x y, G.Adj x y → ∃ a, step a x = y
  distinct : ∀ x, Function.Injective (fun a => step a x)

theorem factor (hreg : ∀ x, (G.neighborSet x).ncard = d) : Nonempty (Factor G d) := by
  have ht (y : V) : {x | G.Adj x y}.ncard = d := by
    have he : {x | G.Adj x y} = G.neighborSet y := by
      ext x
      exact G.adj_comm x y
    rw [he, hreg]
  obtain ⟨step, ha, hi⟩ := Decomp.konig_fin d G.Adj hreg ht
  refine ⟨⟨step, ha, ?_, hi⟩⟩
  intro x y hxy
  have he : Set.range (fun a => step a x) = G.neighborSet x := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact ha a x
    · rw [hreg, Set.ncard_range_of_injective (hi x), Nat.card_eq_fintype_card, Fintype.card_fin]
  exact (show y ∈ Set.range (fun a => step a x) from he.symm ▸
    (show y ∈ G.neighborSet x from hxy))

end PermutationDecompositions.ProductMoves
