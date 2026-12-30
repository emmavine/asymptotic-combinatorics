module

public import PerfectCovers.Holes.Skeleton

@[expose] public section

/-! A nonnegative correction of all three line sums at once. -/

namespace PerfectCovers.Holes

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {m d : ℕ}

namespace Completion

def x (w : Array3 m) (i : Fin m) : ℝ := ∑ j, xy w i j
def y (w : Array3 m) (j : Fin m) : ℝ := ∑ i, xy w i j
def z (w : Array3 m) (k : Fin m) : ℝ := ∑ i, xz w i k
def total (w : Array3 m) : ℝ := ∑ i, x w i

theorem row_xz (w : Array3 m) (i : Fin m) : ∑ k, xz w i k = x w i := by
  simp only [x,xz,xy,sum_sub_distrib]
  rw [sum_comm (f := fun k j => w i j k)]

theorem row_yz (w : Array3 m) (j : Fin m) : ∑ k, yz w j k = y w j := by
  simp only [y,yz,xy,sum_sub_distrib]
  rw [sum_comm (f := fun k i => w i j k)]

theorem col_yz (w : Array3 m) (k : Fin m) : ∑ j, yz w j k = z w k := by
  simp only [z,yz,xz,sum_sub_distrib]
  rw [sum_comm (f := fun j i => w i j k)]

theorem sum_y (w : Array3 m) : ∑ j, y w j = total w := by
  unfold total x y
  rw [sum_comm]

theorem sum_z (w : Array3 m) : ∑ k, z w k = total w := by
  unfold total z
  rw [sum_comm]
  exact sum_congr rfl fun i _ => row_xz w i

/-- Add the line deficits, the unused plane budgets and the total deficit. -/
def filled (w : Array3 m) (d : ℕ) : Array3 m := fun i j k =>
  (w i j k + (xy w i j + xz w i k + yz w j k) / m +
    ((d - x w i) + (d - y w j) + (d - z w k)) / (m:ℝ)^2 +
    total w / (m:ℝ)^3) / scale m d

theorem scale_pos (m d : ℕ) : 0 < scale m d := zero_lt_one.trans_le (scale_ge_one m d)

theorem dominates {w : Array3 m} (hw : Deficits w d) (i j k : Fin m) :
    w i j k ≤ scale m d * filled w d i j k := by
  have ha := hw.xy_nonneg i j
  have hb := hw.xz_nonneg i k
  have hc := hw.yz_nonneg j k
  have hx : 0 ≤ (d:ℝ) - x w i := sub_nonneg.mpr (hw.x_le i)
  have hy : 0 ≤ (d:ℝ) - y w j := sub_nonneg.mpr (hw.y_le j)
  have hz : 0 ≤ (d:ℝ) - z w k := sub_nonneg.mpr (hw.z_le k)
  have ht : 0 ≤ total w := sum_nonneg fun p _ =>
    sum_nonneg fun q _ => hw.xy_nonneg p q
  rw [filled,mul_div_cancel₀ _ (scale_pos _ _).ne']
  exact ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))

theorem symbol_sum (w : Array3 m) (d : ℕ) (hm : 0 < m) (i j : Fin m) :
    ∑ k, filled w d i j k = 1 := by
  have h : ∑ k, w i j k = 1 - xy w i j := by unfold xy; ring
  unfold filled
  rw [← sum_div,div_eq_iff (scale_pos _ _).ne']
  simp only [sum_add_distrib,← sum_div,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,h,row_xz,row_yz,sum_z]
  unfold scale
  field_simp
  ring

theorem column_sum (w : Array3 m) (d : ℕ) (hm : 0 < m) (i k : Fin m) :
    ∑ j, filled w d i j k = 1 := by
  have h : ∑ j, w i j k = 1 - xz w i k := by unfold xz; ring
  unfold filled
  rw [← sum_div,div_eq_iff (scale_pos _ _).ne']
  simp only [sum_add_distrib,← sum_div,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,h,col_yz,sum_y]
  rw [show ∑ j, xy w i j = x w i from rfl]
  unfold scale
  field_simp
  ring

theorem row_sum (w : Array3 m) (d : ℕ) (hm : 0 < m) (j k : Fin m) :
    ∑ i, filled w d i j k = 1 := by
  have h : ∑ i, w i j k = 1 - yz w j k := by unfold yz; ring
  unfold filled
  rw [← sum_div,div_eq_iff (scale_pos _ _).ne']
  simp only [sum_add_distrib,← sum_div,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,h]
  rw [show ∑ i, xy w i j = y w j from rfl,show ∑ i, xz w i k = z w k from rfl,
    show ∑ i, x w i = total w from rfl]
  unfold scale
  field_simp
  ring

end Completion

open Completion

theorem complete : Complete := by
  intro m d hm w hw
  refine ⟨filled w d, ⟨?_, symbol_sum w d hm, column_sum w d hm, row_sum w d hm⟩,
    dominates hw⟩
  intro i j k
  exact nonneg_of_mul_nonneg_right ((hw.nonneg i j k).trans (dominates hw i j k))
    (scale_pos _ _)

end

end PerfectCovers.Holes
