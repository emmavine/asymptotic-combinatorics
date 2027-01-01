module

public import SpectralFactors.Bipartite.Matching
public import SpectralFactors.Bipartite.Permanent

@[expose] public section

/-! The weak permanent estimate counts perfect matchings of a regular bipartite graph. -/

namespace SpectralFactors.Bipartite

open Finset Real
open scoped Classical

noncomputable section

open Equiv

variable {V : Type} [Fintype V] {G : Edges V} {A : Finset V} {r : ℕ}

def perfect (G : Edges V) := univ.filter fun M => M ⊆ G ∧ Regular M 1

@[simp] lemma mem_perfect {M : Edges V} :
    M ∈ perfect G ↔ M ⊆ G ∧ Regular M 1 := by simp [perfect]

lemma ways_to_perfect (G : Edges V) (b : ↥(left univ A) ≃ ↥(right univ A)) :
    (Relation.ways (Across G univ A) b).card ≤ (perfect G).card := by
  let f := fun p : Perm ↥(left univ A) => edgesOf (p.trans b)
  refine card_le_card_of_injOn f ?_ ?_
  · intro p hp
    have hh := (mem_filter.mp hp).2
    exact mem_perfect.mpr ⟨edgesOf_sub (f := p.trans b) hh,
      fun x => edgesOf_one (p.trans b) x (mem_univ _)⟩
  · intro p _ q _ h
    have he : p.trans b = q.trans b := edgesOf_injective h
    exact Equiv.ext fun x => b.injective (DFunLike.congr_fun he x)

lemma half_card (b : ↥(left univ A) ≃ ↥(right univ A)) :
    (Fintype.card ↥(left univ A) : ℝ) = Fintype.card V / 2 := by
  have he := Fintype.card_congr b
  rw [Fintype.card_coe,Fintype.card_coe] at he
  have hh := classes_card univ A
  rw [card_univ, ← he] at hh
  have hh' : ((left univ A).card : ℝ) + (left univ A).card = Fintype.card V := by
    exact_mod_cast hh
  rw [Fintype.card_coe]
  linarith

theorem many_perfect (hs : Simple G) (hg : Piece G r) (hp : 0 < r) :
    exp ((Fintype.card V : ℝ) / 2 * (log r - 1)) ≤ ((perfect G).card : ℝ) := by
  obtain ⟨hr,A,hc⟩ := hg
  have hU (x : V) (_ : x ∈ univ) : deg G x = r := hr x
  obtain ⟨b,hb⟩ := exists_bijection hs (carried_univ G) hc hp hU
  have hx := Relation.many_ways (Across G univ A) b hp
    (row_size hs (carried_univ G) hc hU) (col_size hs (carried_univ G) hc hU)
  rw [half_card b] at hx
  exact hx.trans (Nat.cast_le.mpr (ways_to_perfect G b))

end

end SpectralFactors.Bipartite
