module

public import SpectralFactors.Graph.Boundary

@[expose] public section

/-! Changes to a cut upon adding or deleting vertices. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}

variable [Fintype V]

lemma cut_growth (h : Simple G) (ht : S ⊆ T) :
    (cut G T).card ≤ (cut G S).card + ∑ x ∈ T \ S, deg G x := by
  rw [cut_card h, cut_card h, ← sum_sdiff ht]
  rw [add_comm]
  exact add_le_add (sum_le_sum fun _ _ => card_le_card (sdiff_subset_sdiff (Subset.refl _) ht))
    (sum_le_sum fun x _ => (card_le_card sdiff_subset).trans_eq (card_nbr h x))

lemma cut_union (h : Simple G) (hd : Disjoint S T)
    (hn : ∀ x ∈ S, ∀ y ∈ T, y ∉ nbr G x) :
    (cut G (S ∪ T)).card = (cut G S).card + (cut G T).card := by
  rw [cut_card h, cut_card h, cut_card h, sum_union hd]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    have ht := hn x hx
    apply congrArg Finset.card
    ext y
    simp only [mem_sdiff, mem_union]
    grind
  · refine sum_congr rfl fun y hy => ?_
    apply congrArg Finset.card
    ext x
    have hu : x ∈ S → x ∉ nbr G y := fun hx hxy => hn x hx y hy (nbr_symm.mp hxy)
    simp only [mem_sdiff, mem_union]
    grind

lemma induced_erase (G : Edges V) (S : Finset V) (x : V) :
    induced G (S.erase x) = induced G S \ starAt (induced G S) x := by
  ext e
  have hh : e ⊆ S.erase x ↔ e ⊆ S ∧ x ∉ e := by
    constructor
    · intro he
      exact ⟨he.trans (erase_subset _ _),fun hx => (mem_erase.mp (he hx)).1 rfl⟩
    · rintro ⟨he, hn⟩ y hy
      exact mem_erase.mpr ⟨by rintro rfl; contradiction, he hy⟩
  simp only [mem_sdiff, mem_star, mem_induced, hh]
  tauto

lemma cut_erase (h : Simple G) (hx : x ∈ S) :
    (cut G (S.erase x)).card + deg G x =
      (cut G S).card + 2 * (nbr G x ∩ S).card := by
  have hs := card_sdiff_add_card_eq_card (star_sub (induced G S) x)
  rw [← induced_erase] at hs
  have ht := deg_induced h hx
  unfold deg at ht
  rw [ht] at hs
  have hl := add_sum_erase S (deg G) hx
  rw [h.sum_deg_split, h.sum_deg_split] at hl
  omega

end

end SpectralFactors
