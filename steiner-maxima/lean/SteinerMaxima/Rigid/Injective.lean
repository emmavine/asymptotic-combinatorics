module

public import SteinerMaxima.Rigid.Slice

@[expose] public section

/-! Uniqueness of the third point forces global injectivity of the decoded labels. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ : ℝ} {E : System n}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]
  {s : H → Column n} {a : Fin n → G} {C : G}

variable {U Z : Finset (Fin n)} {x y z t : Fin n}

def offset (a : Fin n → G) (C : G) (U : Finset (Fin n)) := C - ∑ i ∈ U, a i

theorem pair_size (hU : U.card+3 = d) (hx : x ∉ U) (hy : y ∉ U) (hne : x ≠ y) :
    (insert x (insert y U)).card+1 = d := by
  rw [card_insert_of_notMem (by simp [hne,hx]),card_insert_of_notMem hy]
  omega

theorem third_unique (he : IsDesign d E) (hU : U.card+3 = d) (hx : x ∉ U) (hy : y ∉ U)
    (hne : x ≠ y) (hz : insert z (insert x (insert y U)) ∈ E)
    (ht : insert t (insert x (insert y U)) ∈ E) : z = t := by
  obtain ⟨_,_,hh⟩ := Design.unique_extension he _ (pair_size hU hx hy hne)
  exact ((hh _).mp hz).trans ((hh _).mp ht).symm

theorem Slice.third (hs : Slice d E a C U Z) (he : IsDesign d E)
    (hx : x ∈ Z) (hy : y ∉ U) (hne : x ≠ y) :
    ∃ z, z ∉ U ∧ z ≠ x ∧ z ≠ y ∧ insert z (insert x (insert y U)) ∈ E ∧
      a x + a y + a z = offset a C U := by
  have hx' := hs.outside _ hx
  obtain ⟨z,hz,hb⟩ := Design.unique_extension he _ (pair_size hs.width hx' hy hne)
  have hz' : z ≠ x ∧ z ≠ y ∧ z ∉ U := by simpa using hz
  have hm := (hb z).mpr rfl
  refine ⟨z,hz'.2.2,hz'.1,hz'.2.1,hm,?_⟩
  have hc := hs.clean _ hx _ hm (by
    intro j hj
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hj))) (by simp)
  rw [sum_insert hz,sum_insert (by simp [hne,hx']),sum_insert hy] at hc
  rw [offset,← hc]
  abel

theorem labels_injective (h : Scale d n δ) (he : IsDesign d E)
    (hl : Labels d E δ a C) : Function.Injective a := by
  intro v w hvw
  by_contra hne
  obtain ⟨U,Z,hs,hv,hw⟩ := slice_exists h he hl v w
  let I := Z \ ({v,w} : Finset (Fin n))
  have hg (i : I) : i.val ∈ Z ∧ i.val ≠ v ∧ i.val ≠ w := by
    obtain ⟨hi,hj⟩ := mem_sdiff.mp i.property
    exact ⟨hi,by simpa using hj⟩
  have ht (i : I) : ∃ z, z ∈ repeated a ∧ z ∉ U ∧ z ≠ v ∧
      insert z (insert i.val (insert v U)) ∈ E := by
    obtain ⟨hi,hiv,hiw⟩ := hg i
    obtain ⟨z,hz,hzi,hzv,hbz,hez⟩ := hs.third he hi hv hiv
    obtain ⟨t,_,_,_,hbt,het⟩ := hs.third he hi hw hiw
    rw [hvw] at hez
    have ha : a t = a z := add_left_cancel (het.trans hez.symm)
    have htz : t ≠ z := by
      rintro rfl
      apply hne
      refine third_unique he hs.width (hs.outside i.val hi) hz hzi.symm ?_ ?_
      · simpa only [insert_comm] using hbz
      · simpa only [insert_comm] using hbt
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,t,htz,ha⟩,hz,hzv,hbz⟩
  choose z hz hu hne' hb using ht
  let f (i : I) : ↥(repeated a) := ⟨z i,hz i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have heq : z i = z j := congrArg Subtype.val hij
    apply Subtype.ext
    refine third_unique he hs.width (hu i) hv (hne' i) ?_ ?_
    · simpa only [insert_comm] using hb i
    · simpa only [insert_comm,← heq] using hb j
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  have hcnt : Z.card ≤ I.card+2 := by
    have hh := card_sdiff_add_card Z ({v,w} : Finset (Fin n))
    have hle : Z.card ≤ (Z ∪ ({v,w} : Finset (Fin n))).card := card_le_card subset_union_left
    have hp := card_insert_le v ({w} : Finset (Fin n))
    rw [card_singleton] at hp
    unfold I
    omega
  have := hl.rare
  have := hs.large
  have := h.size
  omega

end

end SteinerMaxima.Rigid
