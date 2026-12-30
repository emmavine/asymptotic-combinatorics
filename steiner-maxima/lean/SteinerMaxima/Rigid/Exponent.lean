module

public import SteinerMaxima.Rigid.Injective

@[expose] public section

/-! Large fibers of the doubling and tripling maps on the label group. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ : ℝ} {E : System n}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]
  {s : H → Column n} {a : Fin n → G} {C : G}

variable {Y W : Finset G} {D u : G}

structure Dense (Y W : Finset G) (D : G) : Prop where
  large : 3*Fintype.card G < 4*W.card
  sub : W ⊆ Y
  fill : ∀ x ∈ W, ∀ y ∈ Y, x ≠ y → ∃ z ∈ Y, z ≠ x ∧ x+y+z = D

theorem affine_constant {k : ℕ} (hm : Fintype.card G < 2*W.card)
    (hh : ∀ x ∈ W, k • x = D) : (∀ x : G, k • x = 0) ∧ D = 0 := by
  have he (t : G) : ∃ x ∈ W, x+t ∈ W := by
    by_contra! h
    have hc : W.card ≤ Wᶜ.card := card_le_card_of_injOn (fun x => x+t)
      (fun x hx => mem_compl.mpr (h x hx))
      (fun _ _ _ _ e => add_right_cancel e)
    rw [card_compl] at hc
    omega
  have hz (t : G) : k • t = 0 := by
    obtain ⟨x,hx,hxt⟩ := he t
    have ht := hh _ hxt
    rw [smul_add,hh x hx] at ht
    exact add_left_cancel (ht.trans (add_zero D).symm)
  obtain ⟨x,hx,_⟩ := he 0
  exact ⟨hz,(hh x hx).symm.trans (hz x)⟩

theorem Dense.missing (h : Dense Y W D) (hu : u ∉ Y) :
    (∀ x : G, (2:ℕ) • x = 0) ∧ u = D := by
  let T := W.filter fun x => D-u-x ∈ W
  have hm : Fintype.card G < 2*T.card := by
    have hc : (W \ T).card ≤ Wᶜ.card := by
      refine card_le_card_of_injOn (fun x => D-u-x) ?_ ?_
      · intro x hx
        obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
        exact mem_compl.mpr fun hg => hx' (mem_filter.mpr ⟨hx,hg⟩)
      · intro x _ y _ he
        exact sub_right_inj.mp he
    rw [card_compl,card_sdiff_of_subset (filter_subset _ _)] at hc
    change W.card - T.card ≤ Fintype.card G - W.card at hc
    have := h.large
    omega
  have hh (x : G) (hx : x ∈ T) : (2:ℕ) • x = D-u := by
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    by_cases hxy : x = D-u-x
    · rw [two_nsmul]
      exact (eq_sub_iff_add_eq.mp hxy)
    obtain ⟨z,hz,_,he⟩ := h.fill x hx _ (h.sub hy) hxy
    have heq : z = u := by
      apply add_left_cancel (a := x+(D-u-x))
      rw [he]
      abel
    exact (hu (heq ▸ hz)).elim
  obtain ⟨hz,he⟩ := affine_constant hm hh
  exact ⟨hz,(sub_eq_zero.mp he).symm⟩

theorem Dense.full (h : Dense Y W D) (hy : Y = univ) :
    (∀ x : G, (3:ℕ) • x = 0) ∧ D = 0 := by
  apply affine_constant (W := W) (by have := h.large; omega)
  intro x hx
  let y := D-(x+x)
  by_cases hxy : x = y
  · have hh : x+(x+x) = D := eq_sub_iff_add_eq.mp hxy
    rw [← hh]
    abel
  obtain ⟨z,_,hz,he⟩ := h.fill x hx y (by simp [hy]) hxy
  apply (hz _).elim
  apply add_left_cancel (a := x+y)
  rw [he]
  unfold y
  abel

theorem Slice.dense {U Z : Finset (Fin n)} (hs : Slice d E a C U Z)
    (he : IsDesign d E) (hl : Labels d E δ a C) (hi : Function.Injective a)
    (hn : 0 < n) :
    Dense (Uᶜ.image a) (Z.image a) (offset a C U) := by
  refine ⟨?_,?_,?_⟩
  · rw [card_image_of_injective _ hi]
    have := hs.large
    have := hl.few
    omega
  · apply image_mono
    exact fun x hx => mem_compl.mpr (hs.outside x hx)
  · intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz,hzu,_,_,heq⟩ := hs.third he hu (mem_compl.mp hv)
      (fun hh => hxy (congrArg a hh))
    exact ⟨a z,mem_image.mpr ⟨z,mem_compl.mpr hz,rfl⟩,fun hh => hzu (hi hh),heq⟩

end

end SteinerMaxima.Rigid
