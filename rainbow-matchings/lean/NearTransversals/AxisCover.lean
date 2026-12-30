module

public import NearTransversals.TailBounds

@[expose] public section

/-! The additional constant axis and the caps of the marked polynomial. -/

namespace NearTransversals

open Contour Finset Prox
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {u z : Point n} {w : Array3 n} {A : Finset (Point n)} {ε : ℝ}

theorem overlap_self (hu : UnitBlocks u) (i : Fin 3) : overlap u u i = 1 := by
  have he : energy (block u i) = 1 := hu i
  exact (herm_self (block u i)).trans (by rw [he, Complex.ofReal_one])

theorem overlap_flip (u z : Point n) (i : Fin 3) :
    overlap u z i = conj (overlap z u i) := herm_swap (block u i) (block z i)

theorem ZeroMeans.axis (hu : ZeroMeans u) (i : Fin 3) : overlap (center n) u i = 0 := by
  simp only [overlap, center, ← mul_sum, hu i, mul_zero]

theorem freeForm_single (hn : 0 < n) (hz : UnitBlocks z) (i : Fin 3) :
    ‖freeForm z‖ ≤ ‖overlap (center n) z i‖ := by
  rw [freeForm, norm_prod]
  simpa only [prod_singleton] using prod_le_prod_of_subset_of_le_one₀
    (singleton_subset_iff.mpr (mem_univ i)) (fun _ _ => norm_nonneg _)
      (fun j _ _ => overlap_bound (unit_center hn) hz j)

theorem marked_large {ζ : ℂ} (h : 1-ε ≤ ‖marked w ζ z‖) :
    1-ε ≤ ‖form w z‖ ∨ 1-ε ≤ ‖freeForm z‖ := by
  have hd : ‖1+(‖ζ‖:ℂ)‖ = 1+‖ζ‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [marked, norm_div, hd, le_div_iff₀ (by positivity)] at h
  have hh := h.trans (norm_add_le _ _)
  rw [norm_mul] at hh
  by_contra! hbad
  linarith [hbad.1, mul_le_mul_of_nonneg_left hbad.2.le (norm_nonneg ζ)]

open scoped Classical in
def allAxes (A : Finset (Point n)) : Finset (Point n) := insert (center n) A

theorem mem_axes : u ∈ allAxes A ↔ u = center n ∨ u ∈ A := mem_insert

theorem Cover.center_out (h : Cover w ε A) (hn : 0 < n) : center n ∉ A := by
  intro hc
  have h0 := (h.good _ hc).1.axis 0
  rw [overlap_self (unit_center hn)] at h0
  exact one_ne_zero h0

theorem Cover.card_axes (h : Cover w ε A) (hn : 0 < n) : (allAxes A).card ≤ 2*n+1 := by
  rw [allAxes, card_insert_of_notMem (h.center_out hn)]
  exact Nat.succ_le_succ h.size

theorem Cover.axes_unit (h : Cover w ε A) (hn : 0 < n) (hu : u ∈ allAxes A) :
    UnitBlocks u := by
  rcases mem_axes.mp hu with rfl | hu
  · exact unit_center hn
  obtain ⟨_,_,hs⟩ := (h.good _ hu).2
  exact hs.1

theorem Cover.axes_separate (h : Cover w ε A) (he : 0 ≤ ε) (hu : u ∈ allAxes A)
    {v : Point n} (hv : v ∈ allAxes A) (hne : v ≠ u) (i : Fin 3) :
    ‖overlap v u i‖ ≤ 12*ε := by
  rcases mem_axes.mp hu with rfl | hu <;> rcases mem_axes.mp hv with rfl | hv
  · exact (hne rfl).elim
  · rw [overlap_flip, (h.good _ hv).1.axis, map_zero, norm_zero]
    positivity
  · rw [(h.good _ hu).1.axis, norm_zero]
    positivity
  · exact h.separate _ hv _ hu hne i

theorem Cover.marked_axes (h : Cover w ε A) (hn : 0 < n) (he : 0 ≤ ε) (ζ : ℂ)
    (hz : UnitBlocks z) (hh : 1-ε ≤ ‖marked w ζ z‖) :
    ∃ u ∈ allAxes A, ∀ i, 1-‖overlap u z i‖^2 ≤ 256*ε := by
  rcases marked_large hh with hf | hf
  · obtain ⟨v,hv,hb⟩ := h.covers z hz hf
    exact ⟨v,mem_axes.mpr hv,hb⟩
  refine ⟨center n,mem_axes.mpr (.inl rfl),fun i => ?_⟩
  have hb := hf.trans (freeForm_single hn hz i)
  nlinarith [sq_nonneg (1-‖overlap (center n) z i‖)]

theorem Cover.residual_eq (h : Cover w ε A) (hn : 0 < n) (α : ℝ) (z : Point n) :
    residual α A z = test z - ∑ u ∈ allAxes A, sector α u z := by
  rw [residual, allAxes, sum_insert (h.center_out hn), ← sub_sub]

end

end NearTransversals
