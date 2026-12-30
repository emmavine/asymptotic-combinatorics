module

public import PerfectCovers.Stability.Skeleton
public import PerfectCovers.Full.PhaseLoss

@[expose] public section

/-! Rounding coordinates to the circle, including the case of a zero coordinate. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

namespace Stability

/-- The value at zero is deliberately fixed and nonzero. -/
def unit (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖:ℂ)

theorem norm_unit (z : ℂ) : ‖unit z‖ = 1 := by
  unfold unit
  split
  · exact norm_one
  · rename_i h
    rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

theorem recover (z : ℂ) : (‖z‖:ℂ)*unit z = z := by
  unfold unit
  split
  · rename_i h
    simp [h]
  · rename_i h
    exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)

theorem adjust (z w : ℂ) (hw : ‖w‖ = 1) (he : (‖z‖:ℂ)*w = z) :
    ‖w-z‖ = |‖z‖ - 1| := by
  calc
    _ = ‖((‖z‖:ℂ)-1)*w‖ := by rw [sub_mul,one_mul,he,norm_sub_rev]
    _ = _ := by rw [norm_mul,hw,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]

theorem unit_defect (z : ℂ) : ‖unit z - z‖ ≤ Words.defect z := by
  rw [adjust z _ (norm_unit z) (recover z),Words.defect,
    show ‖z‖^2-1 = (‖z‖-1)*(‖z‖+1) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖z‖+1)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg z])

theorem triple (a b c : ℂ) :
    ‖conj (unit c) - unit a * unit b‖^2 ≤ 4*‖a*b*c-1‖^2 := by
  let w := unit a * unit b * unit c
  have hw : ‖w‖ = 1 := by simp [w,norm_mul,norm_unit]
  have he : (‖a*b*c‖:ℂ)*w = a*b*c := by
    rw [norm_mul,norm_mul,Complex.ofReal_mul,Complex.ofReal_mul]
    unfold w
    calc
      _ = ((‖a‖:ℂ)*unit a)*((‖b‖:ℂ)*unit b)*((‖c‖:ℂ)*unit c) := by ring
      _ = _ := by rw [recover,recover,recover]
  have hd : ‖w-a*b*c‖ ≤ ‖a*b*c-1‖ := by
    rw [adjust _ _ hw he]
    simpa only [norm_one] using abs_norm_sub_norm_le (a*b*c) (1:ℂ)
  have hf : ‖w-1‖ ≤ 2*‖a*b*c-1‖ := by linarith [norm_sub_le_norm_sub_add_norm_sub w (a*b*c) 1]
  have hu : ‖conj (unit c) - unit a*unit b‖ = ‖w-1‖ := by
    rw [← mul_one ‖_ - _‖,← norm_unit c,← norm_mul,sub_mul,Complex.conj_mul',norm_unit,
      Complex.ofReal_one,one_pow,norm_sub_rev]
  rw [hu]
  exact (pow_le_pow_left₀ (norm_nonneg _) hf 2).trans_eq (by ring)

end Stability

end

end PerfectCovers
