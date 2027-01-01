module

public import ProperPlex.CellBounds.Trig
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! # A logarithmic comparison without a complex logarithm -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

/-- An elementary real logarithm remainder, including either sign. -/
theorem log_remainder {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 - u) + u| ≤ 2 * u ^ 2 := by
  have hh := abs_le.mp hu
  have hp : 0 < 1 - u := by linarith
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, ← one_div] at h₂
  have h₃ : 1 / (1 - u) ≤ 1 + u + 2 * u ^ 2 := by
    rw [div_le_iff₀ hp]
    linarith only [mul_nonneg (sq_nonneg u) (by linarith only [hh.2] : 0 ≤ 1 - 2 * u)]
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, sq_nonneg u]

theorem mixed_arithmetic {D T : ℝ} (hd : 0 ≤ D) (ht : 0 ≤ T) :
    (D ^ 2 + 2 * D * T) ^ 2 +
      ((D ^ 2 + 2 * D * T) * (T ^ 2 / 2) + mixedError D T) / 2 ≤ 8 * mixedError D T := by
  unfold mixedError
  linarith only [pow_nonneg hd 4, mul_nonneg (pow_nonneg hd 3) ht,
    mul_nonneg (sq_nonneg D) (sq_nonneg T), mul_nonneg hd (pow_nonneg ht 3)]

theorem log_comparison {D T w a B : ℝ}
    (hd : 0 ≤ D) (ht : 0 ≤ T) (hD : D ≤ 1 / 16) (hT : T ≤ 1 / 16)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (hq : 1 - T ^ 2 / 2 ≤ w ^ 2) (hw₁ : w ^ 2 ≤ 1)
    (hδ : |w ^ 2 - a ^ 2| ≤ D ^ 2 / 2 + D * T)
    (hb : |w ^ 2 - a ^ 2 - B| ≤ mixedError D T) :
    0 < w ∧ 0 < a ∧ |Real.log a - Real.log w + B / 2| ≤ 8 * mixedError D T := by
  have hhalf : 1 / 2 ≤ w ^ 2 := by
    linarith only [hq, pow_le_pow_left₀ ht hT 2]
  have hw' : 0 < w := by nlinarith only [hw, hhalf]
  have hq' := pow_pos hw' 2
  let u := (w ^ 2 - a ^ 2) / w ^ 2
  let U := D ^ 2 + 2 * D * T
  have hU : 0 ≤ U := by unfold U; positivity
  have hu : |u| ≤ U := by
    unfold u
    rw [abs_div, abs_of_pos hq', div_le_iff₀ hq']
    exact hδ.trans (le_trans (by unfold U; linarith : D ^ 2 / 2 + D * T ≤ U * (1 / 2))
      (mul_le_mul_of_nonneg_left hhalf hU))
  have hU' : U ≤ 1 / 2 := by
    unfold U
    linarith only [pow_le_pow_left₀ hd hD 2, mul_le_mul hD hT ht (by norm_num)]
  have he : u * w ^ 2 = w ^ 2 - a ^ 2 := div_mul_cancel₀ _ hq'.ne'
  have hu' : 0 < 1 - u := by linarith only [le_of_abs_le (hu.trans hU')]
  have hr : 1 - u = a ^ 2 / w ^ 2 := by rw [eq_div_iff hq'.ne']; linarith only [he]
  have ha' : 0 < a := by
    have := mul_pos hu' hq'
    nlinarith only [this, he, ha]
  have hl := log_remainder (hu.trans hU')
  rw [hr, Real.log_div (by positivity) hq'.ne', Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  have hsq : u ^ 2 ≤ U ^ 2 := (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hu 2)
  have he' : |u - (w ^ 2 - a ^ 2)| ≤ U * (T ^ 2 / 2) := by
    rw [← he, show u - u * w ^ 2 = u * (1 - w ^ 2) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hw₁)]
    exact mul_le_mul hu (by linarith only [hq]) (sub_nonneg.mpr hw₁) hU
  have hm := mixed_arithmetic hd ht
  change U ^ 2 + (U * (T ^ 2 / 2) + mixedError D T) / 2 ≤ _ at hm
  refine ⟨hw', ha', abs_le.mpr ?_⟩
  rw [abs_le] at hl he' hb
  constructor <;> linarith only [hl.1, hl.2, hsq, he'.1, he'.2, hb.1, hb.2, hm]

end ProperPlex.Fourier

end
