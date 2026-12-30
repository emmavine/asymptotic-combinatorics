module

public import NearTransversals.SingleOrder
public import NearTransversals.SingleGeometry

@[expose] public section

/-! A symmetric polystochastic array from a family of triples. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ} {E : System n}

theorem incidence_rotate (E : System n) (x y z : Fin n) :
    incidence E x y z = incidence E y z x := by
  have ht : ({x,y,z} : Finset (Fin n)) = {y,z,x} := by ext a; simp; tauto
  have he : x=y ∧ y=z ↔ y=z ∧ z=x := by grind
  simp only [incidence,ht,he]

theorem incidence_cyclic (E : System n) : Cyclic (incidence E) := by
  intro i
  funext x y z
  fin_cases i
  · rfl
  · exact incidence_rotate E z x y
  · exact (incidence_rotate E x y z).symm

theorem incidence_unique (h : IsSteiner E) (x y : Fin n) :
    ∃! z : Fin n, (x=y ∧ y=z) ∨ ({x,y,z} : Finset (Fin n)) ∈ E := by
  by_cases hxy : x = y
  · subst y
    refine ⟨x,Or.inl ⟨rfl,rfl⟩,?_⟩
    rintro z (⟨_,he⟩|hz)
    · exact he.symm
    · exact False.elim ((card_triple_eq_three_iff.mp (h.1 _ hz)).1 rfl)
  obtain ⟨t,⟨ht,hx,hy⟩,_⟩ := h.2 x y hxy
  have hs : ({x,y} : Finset (Fin n)) ⊆ t := by
    intro a ha
    simp at ha
    rcases ha with rfl | rfl <;> assumption
  obtain ⟨z,hz,he⟩ := exists_eq_insert_iff.mpr ⟨hs,by rw [card_pair hxy,h.1 _ ht]⟩
  have ht' : ({x,y,z} : Finset (Fin n)) = t := by rw [← he]; ext; simp; tauto
  refine ⟨z,Or.inr (ht' ▸ ht),?_⟩
  rintro r (⟨h',_⟩|hr)
  · contradiction
  have hh := block_eq h hr ht hxy (by simp) (by simp) hx hy
  have hm : r ∈ t := by rw [← hh]; simp
  obtain ⟨_,hxr,hyr⟩ := card_triple_eq_three_iff.mp (h.1 _ hr)
  rw [← ht'] at hm
  simpa [Ne.symm hxr,Ne.symm hyr] using hm

theorem incidence_line (h : IsSteiner E) (x y : Fin n) : ∑ z, incidence E x y z = 1 := by
  obtain ⟨z,hz,hu⟩ := incidence_unique h x y
  rw [sum_eq_single z]
  · exact if_pos hz
  · exact fun t _ hne => if_neg (fun ht => hne (hu t ht))
  · simp

theorem incidence_poly (h : IsSteiner E) : Polystochastic (incidence E) where
  nonneg x y z := by unfold incidence; split <;> norm_num
  symbol := incidence_line h
  column x z := by
    conv_lhs =>
      arg 2
      ext y
      rw [← incidence_rotate E z x y]
    exact incidence_line h _ _
  row y z := by
    conv_lhs =>
      arg 2
      ext x
      rw [incidence_rotate E x y z]
    exact incidence_line h _ _

theorem data_of_system (h : IsSteiner E) : Data E :=
  ⟨incidence_poly h,incidence_cyclic E,order_residue h⟩

theorem separation (p : Parameters) : Separation p := by
  intro n hn E hE
  exact ⟨data_of_system hE,uniform_cover (incidence_poly hE) (incidence_cyclic E)
    (p.first.trans hn) p⟩

end

end NearTransversals.OneBlock
