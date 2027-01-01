module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar cosine estimates for two consecutive increments -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

variable {x t D T : ℝ}

/-- The fourth order error polynomial has no term independent of D. -/
def mixedError (D T : ℝ) : ℝ := D ^ 4 + D ^ 3 * T + D ^ 2 * T ^ 2 + D * T ^ 3

theorem cos_defect_lower (hx : |x| ≤ Real.pi) : x ^ 2 / 8 ≤ 1 - Real.cos x := by
  have hp : (1 : ℝ) / 8 ≤ 2 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [Real.pi_pos, Real.pi_lt_four]
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg x), Real.cos_le_one_sub_mul_cos_sq hx]

theorem cos_defect_upper (x : ℝ) : |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := x)]

theorem cos_small (ht : |t| ≤ T) : 1 - T ^ 2 / 2 ≤ Real.cos t := by
  have hu := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hu
  linarith only [hu, Real.one_sub_sq_div_two_le_cos (x := t)]

theorem cos_change (hx : |x| ≤ D) (ht : |t| ≤ T) :
    |Real.cos t - Real.cos (x + t)| ≤ D ^ 2 / 2 + D * T := by
  rw [Real.cos_add, show Real.cos t - (Real.cos x * Real.cos t - Real.sin x * Real.sin t) =
    (1 - Real.cos x) * Real.cos t + Real.sin x * Real.sin t by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      ((cos_defect_upper _).trans ?_)
    exact div_le_div_of_nonneg_right ((sq_abs _).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) hx 2)) (by norm_num)
  · rw [abs_mul]
    exact mul_le_mul (Real.abs_sin_le_abs.trans hx) (Real.abs_sin_le_abs.trans ht)
      (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem cos_change_error (hx : |x| ≤ D) (hD : D ≤ 1 / 16) (ht : |t| ≤ T) :
    |Real.cos t - Real.cos (x + t) - (x ^ 2 / 2 + x * t)| ≤ mixedError D T := by
  have hd := (abs_nonneg _).trans hx
  have hu := (abs_nonneg _).trans ht
  have h₁ : |(1 - Real.cos x - x ^ 2 / 2) * Real.cos t| ≤ D ^ 4 := by
    rw [abs_mul, show 1 - Real.cos x - x ^ 2 / 2 = -(Real.cos x - (1 - x ^ 2 / 2)) by ring,
      abs_neg]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
    have he := Real.cos_bound (show |x| ≤ 1 by linarith)
    linarith only [he, pow_le_pow_left₀ (abs_nonneg _) hx 4, pow_nonneg (abs_nonneg x) 4]
  have h₂ : |x ^ 2 / 2 * (Real.cos t - 1)| ≤ D ^ 2 * T ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2), abs_sub_comm]
    have hdx : x ^ 2 ≤ D ^ 2 := (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hx 2)
    have hdt : t ^ 2 ≤ T ^ 2 := (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) ht 2)
    exact mul_le_mul (by linarith only [hdx, sq_nonneg x])
      (by linarith only [hdt, sq_nonneg t, cos_defect_upper t]) (abs_nonneg _) (by positivity)
  have h₃ : |(Real.sin x - x) * Real.sin t| ≤ D ^ 3 * T := by
    rw [abs_mul, abs_sub_comm]
    refine mul_le_mul ?_ (Real.abs_sin_le_abs.trans ht) (abs_nonneg _) (by positivity)
    linarith only [Real.abs_sub_sin_le x, pow_nonneg (abs_nonneg x) 3,
      pow_le_pow_left₀ (abs_nonneg _) hx 3]
  have h₄ : |x * (Real.sin t - t)| ≤ D * T ^ 3 := by
    rw [abs_mul, abs_sub_comm]
    refine mul_le_mul hx ?_ (abs_nonneg _) hd
    linarith only [Real.abs_sub_sin_le t, pow_nonneg (abs_nonneg t) 3,
      pow_le_pow_left₀ (abs_nonneg _) ht 3]
  rw [Real.cos_add]
  calc
    _ = |(1 - Real.cos x - x ^ 2 / 2) * Real.cos t + (Real.sin x - x) * Real.sin t +
        x ^ 2 / 2 * (Real.cos t - 1) + x * (Real.sin t - t)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₃)) h₂)) h₄)

end ProperPlex.Fourier

end
