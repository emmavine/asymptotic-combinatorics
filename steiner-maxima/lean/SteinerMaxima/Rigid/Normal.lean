module

public import SteinerMaxima.Rigid.Exponent

@[expose] public section

/-! Normalizing the common offset in each of the three possible geometries. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ : ℝ} {E : System n}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]
  {s : H → Column n} {a : Fin n → G} {C : G}

def Kind (d p : ℕ) (o : Bool) : Prop :=
  (d = 3 ∧ p = 3 ∧ o = false) ∨ (d = 3 ∧ p = 2 ∧ o = true) ∨
    (d = 4 ∧ p = 2 ∧ o = false)

structure Normal (d : ℕ) (E : System n) (a : Fin n → G) (C : G)
    (p : ℕ) (o : Bool) (b : Fin n → G) : Prop where
  kind : Kind d p o
  exp : ∀ x : G, p • x = 0
  inj : Function.Injective b
  cover : ∀ y, (∃ i, b i = y) ↔ o = false ∨ y ≠ 0
  good : ∀ B ∈ E, (∑ i ∈ B, a i) = C → ∑ i ∈ B, b i = 0

theorem Dense.only_hole {Y W : Finset G} {D u : G} (h : Dense Y W D) (hu : u ∉ Y) :
    ∀ x, x ∈ Y ↔ x ≠ D := by
  obtain ⟨_,rfl⟩ := h.missing hu
  intro x
  constructor
  · intro hx hxd
    exact hu (hxd ▸ hx)
  · intro hx
    by_contra hm
    exact hx (h.missing hm).2

theorem triples {Z : Finset (Fin n)} (hs : Slice 3 E a C ∅ Z)
    (he : IsDesign 3 E) (hl : Labels 3 E δ a C) (hi : Function.Injective a) (hn : 0 < n) :
    ∃ p o b, Normal 3 E a C p o b := by
  have hd : Dense (univ.image a) (Z.image a) C := by
    simpa [offset] using hs.dense he hl hi hn
  by_cases hy : univ.image a = univ
  · obtain ⟨h3,hc⟩ := hd.full hy
    refine ⟨3,false,a,.inl ⟨rfl,rfl,rfl⟩,h3,hi,?_,?_⟩
    · intro y
      have hh : y ∈ univ.image a := by rw [hy]; simp
      simp only [mem_image,mem_univ,true_and] at hh
      simp [hh]
    · exact fun _ _ h => h.trans hc
  · obtain ⟨u,hu⟩ : ∃ u, u ∉ univ.image a := by
      by_contra! h
      exact hy (eq_univ_of_forall h)
    have h2 := (hd.missing hu).1
    refine ⟨2,true,(fun i => a i - C),.inr (.inl ⟨rfl,rfl,rfl⟩),h2,?_,?_,?_⟩
    · exact fun _ _ e => hi (sub_left_inj.mp e)
    · intro y
      have hh := hd.only_hole hu (y+C)
      simpa [sub_eq_iff_eq_add] using hh
    · intro B hB hb
      rw [sum_sub_distrib,hb,sum_const,he.1 _ hB,show (3:ℕ) = 2+1 by rfl,add_smul,
        h2,one_smul,zero_add,sub_self]

theorem quadruples {Z : Finset (Fin n)} {t : Fin n} (hs : Slice 4 E a C {t} Z)
    (he : IsDesign 4 E) (hl : Labels 4 E δ a C) (hi : Function.Injective a) (hn : 0 < n) :
    ∃ p o b, Normal 4 E a C p o b := by
  let T := ({t} : Finset (Fin n))ᶜ
  have hd : Dense (T.image a) (Z.image a) (C-a t) := by
    simpa [offset,T] using hs.dense he hl hi hn
  have ht : a t ∉ T.image a := by
    intro hm
    obtain ⟨x,hx,heq⟩ := mem_image.mp hm
    have := hi heq
    subst x
    simp [T] at hx
  obtain ⟨h2,hc⟩ := hd.missing ht
  have hz : C = 0 := by
    rw [← eq_sub_iff_add_eq.mp hc,← two_nsmul,h2]
  refine ⟨2,false,a,.inr (.inr ⟨rfl,rfl,rfl⟩),h2,hi,?_,fun _ _ h => h.trans hz⟩
  intro y
  simp only [true_or,iff_true]
  by_cases hy : y = a t
  · exact ⟨t,hy.symm⟩
  obtain ⟨i,_,hiy⟩ := mem_image.mp ((hd.only_hole ht y).mpr (by rwa [← hc]))
  exact ⟨i,hiy⟩

theorem normalize (h : Scale d n δ) (he : IsDesign d E) (hl : Labels d E δ a C) :
    ∃ p o b, Normal d E a C p o b := by
  have hi := labels_injective h he hl
  have hn : 0 < n := by have := h.size; omega
  let t : Fin n := ⟨0,hn⟩
  obtain ⟨U,Z,hs,_,_⟩ := slice_exists h he hl t t
  have hh := hs.width
  rcases h.dim with rfl|rfl
  · have hU : U = ∅ := card_eq_zero.mp (by omega)
    subst U
    exact triples hs he hl hi hn
  · obtain ⟨v,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
    exact quadruples hs he hl hi hn

end

end SteinerMaxima.Rigid
