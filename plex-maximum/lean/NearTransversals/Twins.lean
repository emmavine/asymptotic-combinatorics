module

public import NearTransversals.MeanOld

@[expose] public section

/-! Isolated equal triples are detected by the two rows touching either copy. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]

def Twin (A : I → Finset L) (i : I) :=
  (A i).card = 3 ∧ (lone A i).card = 0 ∧ (touch A i).card ≤ 2

def Copied (A : I → Finset L) (σ : Ranking I) (i : I) :=
  ∃ j ∈ before σ i, A j = A i

def Short (A : I → Finset L) := ∀ j, (A j).card ≤ 3

variable {A : I → Finset L} {i j : I} {x : L} {σ : Ranking I}

theorem owners_subset_touch (hx : x ∈ A i) : owners A x ⊆ touch A i :=
  fun _ hj => mem_touch.mpr ⟨x,hx,mem_owners.mp hj⟩

theorem Twin.pos (h : Twin A i) : (A i).Nonempty := card_pos.mp (by rw [h.1]; decide)

theorem Twin.letter (h : Twin A i) (hx : x ∈ A i) : 2 ≤ (owners A x).card := by
  have he : x ∈ common A i := by
    rw [common, card_eq_zero.mp h.2.1, sdiff_empty]
    exact hx
  exact (mem_common.mp he).2

theorem Twin.two (h : Twin A i) : (touch A i).card = 2 := by
  obtain ⟨x,hx⟩ := h.pos
  exact le_antisymm h.2.2 ((h.letter hx).trans (card_le_card (owners_subset_touch hx)))

theorem Twin.owner (h : Twin A i) (hx : x ∈ A i) : owners A x = touch A i :=
  eq_of_subset_of_card_le (owners_subset_touch hx) (h.2.2.trans (h.letter hx))

theorem Twin.same (h : Twin A i) (ha : Short A) (hj : j ∈ touch A i) : A j = A i := by
  symm
  apply eq_of_subset_of_card_le _ ((ha j).trans h.1.ge)
  intro x hx
  exact mem_owners.mp ((h.owner hx).symm ▸ hj)

theorem touch_congr (he : A j = A i) : touch A j = touch A i := by
  rw [touch, touch, he]

theorem Twin.other (h : Twin A i) (ha : Short A) (hj : j ∈ touch A i) : Twin A j := by
  have he := h.same ha hj
  rw [Twin, touch_congr he, lone, he]
  exact h

theorem Twin.partner (h : Twin A i) : ∃ j, j ≠ i ∧ touch A i = {i,j} := by
  have he : ((touch A i).erase i).card = 1 := by
    rw [card_erase_of_mem (self_touch h.pos), h.two]
  obtain ⟨j,hj⟩ := card_eq_one.mp he
  have hn := (mem_erase.mp (show j ∈ (touch A i).erase i by rw [hj]; simp)).1
  exact ⟨j,hn,by rw [← hj, insert_erase (self_touch h.pos)]⟩

theorem Twin.copied (h : Twin A i) (ha : Short A) :
    Copied A σ i ↔ ¬First σ i (touch A i) := by
  constructor
  · rintro ⟨j,hj,he⟩ hf
    obtain ⟨x,hx⟩ := h.pos
    exact (mem_before.mp hj).not_ge (hf j (mem_touch.mpr ⟨x,hx,he.symm ▸ hx⟩))
  · intro hn
    unfold First at hn
    push Not at hn
    obtain ⟨j,hj,hlt⟩ := hn
    exact ⟨j,mem_before.mpr hlt,h.same ha hj⟩

theorem Twin.copied_mean (h : Twin A i) (ha : Short A) :
    (𝔼 σ : Ranking I, flag (Copied A σ i)) = 1/2 := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  simp only [h.copied ha, flag_not, expect_sub_distrib, Fintype.expect_const,
    mean_first (self_touch h.pos), h.two]
  norm_num

end

end NearTransversals.Reveal
