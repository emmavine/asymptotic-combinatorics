module

public import PermutationDecompositions.Data

@[expose] public section

/-! Separating coordinates of a finite set and bounding the neighbours lost. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Local

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} (M : Moves G A ι) {H K : ℝ}

def varies (U : Finset V) : Finset ι :=
  univ.filter fun i => ∃ x ∈ U, ∃ y ∈ U, M.coord x i ≠ M.coord y i

theorem varies_nonempty {U : Finset V} (hu : 1 < U.card) : (varies M U).Nonempty := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hu
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (M.separate.ne hxy)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,x,hx,y,hy,hi⟩⟩

theorem split_fibre {U : Finset V} {i : ι} (hi : i ∈ varies M U) :
    ∃ W ⊆ U, W.Nonempty ∧ 2 * W.card ≤ U.card ∧
      ∀ x ∈ W, ∀ y ∈ U, y ∉ W → M.coord x i ≠ M.coord y i := by
  obtain ⟨p,hp,q,hq,hpq⟩ := (mem_filter.mp hi).2
  let L := U.filter fun x => M.coord x i = M.coord p i
  have hpL : p ∈ L := mem_filter.mpr ⟨hp,rfl⟩
  have hqL : q ∉ L := fun e => hpq (mem_filter.mp e).2.symm
  have hsub : L ⊆ U := filter_subset _ _
  by_cases h : 2 * L.card ≤ U.card
  · refine ⟨L,hsub,⟨p,hpL⟩,h,?_⟩
    intro x hx y hy hn he
    exact hn (mem_filter.mpr ⟨hy,he.symm.trans (mem_filter.mp hx).2⟩)
  · refine ⟨U \ L,sdiff_subset,⟨q,mem_sdiff.mpr ⟨hq,hqL⟩⟩,?_,?_⟩
    · rw [card_sdiff_of_subset hsub]
      omega
    intro x hx y hy hn he
    have hyl : y ∈ L := by
      by_contra hk
      exact hn (mem_sdiff.mpr ⟨hy,hk⟩)
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, he.trans (mem_filter.mp hyl).2⟩)

def inside (G : SimpleGraph V) (x : V) (U : Finset V) : Finset V :=
  U.filter fun y => G.Adj x y

theorem compare {U W : Finset V} (x : V) (hx : x ∈ U) (i : ι)
    (hs : ∀ y ∈ U, y ∉ W → M.coord x i ≠ M.coord y i) :
    (inside G x U).card ≤ (inside G x W).card +
      (univ.filter fun t => i ∈ M.supp t ∧ M.supp t ⊆ varies M U).card := by
  let R := univ.filter fun t => i ∈ M.supp t ∧ M.supp t ⊆ varies M U
  have hsub : inside G x U ⊆ inside G x W ∪ R.image (fun t => M.step t x) := by
    intro y hy
    obtain ⟨hu,ha⟩ := mem_filter.mp hy
    by_cases hw : y ∈ W
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,ha⟩)
    obtain ⟨t,rfl⟩ := M.all x y ha
    refine mem_union_right _ (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,rfl⟩)
    · exact (M.changes t x i).mp (hs _ hu hw).symm
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,_,hu,x,hx,(M.changes t x j).mpr hj⟩
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

end Local

end

end PermutationDecompositions
