module

public import ProperPlex.CellBounds.Trig

/-! # A one-sided cosine change estimate on the whole circle -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

variable {x t T q : ℝ}

theorem tilt_sine (hx : |x| ≤ Real.pi) (ht : |t| ≤ T) (hT : T ≤ 1 / 16) :
    x * t - x ^ 2 / 24 - |x| * T ^ 3 / 6 ≤ Real.sin x * Real.sin t := by
  have he : |Real.sin x - x| ≤ 2 / 3 * x ^ 2 := by
    rw [abs_sub_comm]
    have h := mul_le_mul_of_nonneg_right (hx.trans Real.pi_lt_four.le) (sq_nonneg |x|)
    rw [← sq_abs x]
    linarith only [Real.abs_sub_sin_le x, h]
  have h₁ : |(Real.sin x - x) * Real.sin t| ≤ x ^ 2 / 24 := by
    rw [abs_mul]
    exact (mul_le_mul he ((Real.abs_sin_le_abs.trans ht).trans hT)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h₂ : |x * (Real.sin t - t)| ≤ |x| * T ^ 3 / 6 := by
    rw [abs_mul, abs_sub_comm, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((Real.abs_sub_sin_le t).trans ?_) (abs_nonneg _)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 3) (by norm_num)
  linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).1]

theorem tilt_cosine (hx : |x| ≤ Real.pi) (ht : |t| ≤ T) (hT : T ≤ 1 / 16)
    (hq : 1 - T ^ 2 / 2 ≤ q) (hq' : q ≤ 1) :
    q * (x ^ 2 / 16 + x * t - 32 * T ^ 6) ≤ Real.cos t - Real.cos (x + t) := by
  have ht' := (abs_nonneg _).trans ht
  have hs := pow_le_pow_left₀ ht' hT 2
  have hq₀ : 1 / 2 ≤ q := by linarith only [hs, hq]
  have hcos : 15 / 16 ≤ Real.cos t := by linarith only [cos_small ht, hs]
  have h₁ := mul_le_mul (cos_defect_lower hx) hcos (by norm_num)
    (sub_nonneg.mpr (Real.cos_le_one x))
  have h₂ := tilt_sine hx ht hT
  have h₃ : |(1 - q) * (x * t)| ≤ |x| * T ^ 3 / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hq')]
    refine (mul_le_mul (by linarith only [hq] : 1 - q ≤ T ^ 2 / 2)
      (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) (by positivity) (by positivity)).trans_eq ?_
    ring
  have h₄ : |x| ^ 2 = x ^ 2 := sq_abs x
  have h₅ := sq_nonneg (|x| - 32 * T ^ 3)
  have h₆ := mul_le_mul_of_nonneg_right hq' (sq_nonneg x)
  have h₇ := mul_le_mul_of_nonneg_right hq₀ (pow_nonneg ht' 6)
  rw [Real.cos_add]
  linarith only [h₁, h₂, (abs_le.mp h₃).1, h₄, h₅, h₆, h₇, sq_nonneg x, pow_nonneg ht' 6]

end ProperPlex.Fourier

end
