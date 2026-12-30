module

public import NearTransversals.SingleGeometry
public import NearTransversals.SinglePoly
public import NearTransversals.ResidualBounds

@[expose] public section

/-! Axis estimates for the marked cubic restricted to equal blocks. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

variable {n : ℕ} {u : Point n} {z : Plane n} {A : Finset (Point n)} {w : Array3 n}
    {p : Parameters}

def markedPower (w : Array3 n) (ζ : ℂ) (z : Plane n) := marked w ζ (repeatPoint z)

theorem marked_poly (w : Array3 n) (ζ : ℂ) : Contour.Poly (markedPower w ζ) :=
  restrict_poly (NearTransversals.marked_poly _ _)

theorem unit_repeat (hz : energy z = 1) : UnitBlocks (repeatPoint z) := fun _ => hz

theorem marked_formula (w : Array3 n) (ζ : ℂ) (z : Plane n) :
    markedPower w ζ z = (cubicForm w z + ζ*linear z^3) / (1+(‖ζ‖:ℂ)) := by
  have he (i : Fin 3) : overlap (center n) (repeatPoint z) i = linear z := rfl
  simp only [markedPower,marked,cubicForm,freeForm,he,prod_const,card_univ,Fintype.card_fin]

structure Axes (w : Array3 n) (p : Parameters) (A : Finset (Point n)) : Prop where
  cover : RestrictedCover w p.ε Uniform A
  poly : Polystochastic w
  pos : 0 < n

theorem Axes.center_out (h : Axes w p A) : center n ∉ A := by
  intro hc
  have hh := (h.cover.good _ hc).2.2 0
  rw [overlap_self (unit_center h.pos),norm_one] at hh
  linarith [p.tiny]

theorem Axes.size (h : Axes w p A) : (allAxes A).card ≤ 2*n+1 := by
  rw [allAxes,card_insert_of_notMem h.center_out]
  exact Nat.succ_le_succ (h.cover.toNet.size h.poly h.pos (p.tiny.trans (by norm_num)))

theorem Axes.unit (h : Axes w p A) (hu : u ∈ allAxes A) : UnitBlocks u := by
  rcases mem_axes.mp hu with rfl | hu'
  · exact unit_center h.pos
  exact (h.cover.good _ hu').1.1.1

theorem Axes.separated (h : Axes w p A) (hu : u ∈ allAxes A) {v : Point n}
    (hv : v ∈ allAxes A) (hne : v ≠ u) : Apart p.ε v u := by
  rcases mem_axes.mp hu with rfl | hu' <;> rcases mem_axes.mp hv with rfl | hv'
  · exact (hne rfl).elim
  · exact (h.cover.good _ hv').2.2.flip
  · exact (h.cover.good _ hu').2.2
  · exact h.cover.apart _ hv' _ hu' hne

theorem Axes.large (h : Axes w p A) (ζ : ℂ) (hz : energy z = 1)
    (hh : 1-p.ε ≤ ‖markedPower w ζ z‖) :
    ∃ u ∈ allAxes A, 1-‖overlap u (repeatPoint z) 0‖^2 ≤ 256*p.ε := by
  have hb := unit_repeat hz
  rcases marked_large (w := w) (ζ := ζ) (z := repeatPoint z) hh with hf | hf
  · obtain ⟨v,hv,ht⟩ := h.cover.covers _ (uniform_repeat z) ⟨hb,hf⟩
    exact ⟨v,mem_axes.mpr hv,ht 0⟩
  refine ⟨center n,mem_axes.mpr (.inl rfl),?_⟩
  have ht := hf.trans (freeForm_single h.pos hb 0)
  linarith [p.epsilon_pos,sq_nonneg (1-‖overlap (center n) (repeatPoint z) 0‖)]

theorem Axes.rest_eq (h : Axes w p A) (z : Plane n) :
    rest p.α A z = blockTest z - ∑ u ∈ allAxes A, projected p.α u z := by
  rw [rest,allAxes,sum_insert h.center_out,← sub_sub]

end

end NearTransversals.OneBlock
