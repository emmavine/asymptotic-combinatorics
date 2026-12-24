module

public import DenseHost.Encoding
public import OneFactorizations.Common.Matchings

@[expose] public section

/-!
# Small cases

The numbers of ordered one-factorizations of `K_4`, `K_6`, the octahedron, the prism, `K_{3,3}` and the hexagon, checked
by the kernel, as a test of the definitions of `Statement.lean`.
-/

namespace DenseHost

open Finset Equiv OneFactorizations
open scoped Classical

noncomputable section

/-! ## Small graphs -/

/-- For a `g`-regular graph the ordered factorizations are the `g`-tuples of disjoint perfect matchings of the graph. -/
theorem numOrdered_eq_cnt {N g : ℕ} (G : SimpleGraph (Fin (N + 1))) [DecidableRel G.Adj]
    (hG : ∀ v, (univ.filter (G.Adj v)).card = g) :
    numOrdered G g = cnt Apart g ((matchings (N + 1)).filter fun σ => ∀ v, G.Adj v (σ v)) := by
  rw [← natCard_tuples Apart (fun _ _ h => h.symm) (fun a h => h (0 : Fin (N + 1)) rfl), numOrdered_eq, Col,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun F => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1.1 i⟩, fun v => (h2 _ _).2 ⟨i, rfl⟩⟩, h1.2⟩
  · rintro ⟨h1, h2⟩
    have hp : IsPartial F := ⟨fun i => (mem_filter.1 (mem_filter.1 (h1 i)).1).2, h2⟩
    refine ⟨hp, fun u v => ⟨fun huv => ?_, ?_⟩⟩
    · have hinj : Function.Injective fun i => F i u := by
        intro i j hij
        by_contra h
        exact h2 h u hij
      have hsub : univ.image (fun i => F i u) ⊆ univ.filter (G.Adj u) := by
        intro w hw
        obtain ⟨i, _, rfl⟩ := mem_image.1 hw
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (h1 i)).2 u⟩
      have he := eq_of_subset_of_card_le hsub (by
        rw [hG u, card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
      have : v ∈ univ.image (fun i => F i u) := he ▸ mem_filter.2 ⟨mem_univ _, huv⟩
      obtain ⟨i, _, hi⟩ := mem_image.1 this
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact (mem_filter.1 (h1 i)).2 u

end

/-- The octahedron `K_{2,2,2}`: the pairs `{i, i+3}` are the non-edges. -/
def octahedron : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ v ≠ u + 3
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel octahedron.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ v ≠ u + 3))

/-- The triangular prism. -/
def prism : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ (u.val / 3 = v.val / 3 ∨ v = u + 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel prism.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (u.val / 3 = v.val / 3 ∨ v = u + 3)))

/-- `K_{3,3}`. -/
def k33 : SimpleGraph (Fin 6) where
  Adj u v := u.val % 2 ≠ v.val % 2
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel k33.Adj := fun u v => inferInstanceAs (Decidable (u.val % 2 ≠ v.val % 2))

/-- The hexagon. -/
def hexagon : SimpleGraph (Fin 6) where
  Adj u v := v = u + 1 ∨ u = v + 1
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel hexagon.Adj := fun u v => inferInstanceAs (Decidable (v = u + 1 ∨ u = v + 1))

theorem count_k4 : numOrdered (⊤ : SimpleGraph (Fin 4)) 3 = 6 := by
  rw [numOrdered_eq_cnt _ (by decide)]; decide +kernel

theorem count_k6 : numOrdered (⊤ : SimpleGraph (Fin 6)) 5 = 720 := by
  rw [numOrdered_eq_cnt _ (by decide)]; decide +kernel

theorem count_octahedron : numOrdered octahedron 4 = 48 := by
  rw [numOrdered_eq_cnt _ (by decide)]; decide +kernel

theorem count_prism : numOrdered prism 3 = 6 := by
  rw [numOrdered_eq_cnt _ (by decide)]; decide +kernel

theorem count_k33 : numOrdered k33 3 = 12 := by
  rw [numOrdered_eq_cnt _ (by decide)]; decide +kernel

theorem count_hexagon : numOrdered hexagon 2 = 2 := by
  rw [numOrdered_eq_cnt _ (by decide)]; decide +kernel

end DenseHost
