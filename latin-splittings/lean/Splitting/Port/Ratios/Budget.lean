module

/- Adapted from ProperPlex/Ratios/Budget.lean of the library ProperPlex. -/

public import Splitting.Port.Ratios.Comparison

@[expose] public section

namespace ProperPlex.Central
open Finset

noncomputable section

open Window

namespace Fine

variable {N R P : ℝ} (h : Fine N R P)
include h

theorem cube_budget : slack N ≤ radius N R^3 / 64 := by
  have hn := h.n_pos
  have hr := h.r_pos
  have hw : width N R ≤ radius N R :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ h.r_one (by decide)) (Real.sqrt_nonneg _)
  apply le_trans _ (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (h.width_lower.trans hw) 3)
    (by norm_num : (0:ℝ) ≤ 64))
  unfold slack
  field_simp
  exact (by linarith only [h.n_big] : 64 ≤ N).trans (le_self_pow₀ h.n_one (by decide))

theorem square_budget : N^2 * (96 * step N)^2 ≤ step N * slack N := by
  have hn := h.n_pos
  unfold step slack
  field_simp
  norm_num
  exact (by linarith only [h.n_big] : 9216 ≤ N).trans (le_self_pow₀ h.n_one (by decide))

theorem fourth_budget : 32 * (32 * R * step N) * (96 * width N R)^3 ≤
    step N * (radius N R ^ 3 / 64) := by
  have hw := h.width_pos
  have hr := h.r_pos
  have he := h.step_pos
  have hh : radius N R = R * width N R := by unfold radius width; ring
  rw [hh]
  have hx : (32:ℝ) * 32 * 96^3 * 64 ≤ R^2 := by nlinarith only [h.high]
  convert mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ step N * R * width N R ^ 3 / 64)
    using 1 <;> ring

theorem exp_budget : (2 * step N)^2 ≤ step N * (radius N R ^ 3 / 16) := by
  have hn := h.n_one
  have hu := h.radius_pos
  have he := h.step_pos
  apply le_trans _ ((h.square_budget.trans (mul_le_mul_of_nonneg_left h.cube_budget he.le)).trans
    (show step N * (radius N R ^ 3 / 64) ≤ step N * (radius N R ^ 3 / 16) by gcongr; norm_num))
  apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hn))
  gcongr
  norm_num

theorem real_exp {t X : ℝ} (hx : |X| ≤ radius N R)
    (ht : |t + step N * X| ≤ step N * (radius N R ^ 3 / 16)) :
    |Real.exp t - 1 + step N * X| ≤ step N * (radius N R^3 / 8) := by
  have he := h.step_pos
  have hh : |t| ≤ 2 * step N := by
    have hu := mul_le_mul_of_nonneg_left (pow_le_one₀ h.radius_pos.le h.radius_le (n := 3)) he.le
    have hx' := mul_le_mul_of_nonneg_left (hx.trans h.radius_le) he.le
    have ha := abs_sub (t + step N * X) (step N * X)
    rw [add_sub_cancel_right, abs_mul,abs_of_pos he] at ha
    linarith only [ht,hu,hx',ha,he]
  have hv := Real.abs_exp_sub_one_sub_id_le (hh.trans (by linarith only [h.small]))
  have hz := hv.trans ((sq_le_sq.mpr (hh.trans (le_abs_self _))).trans h.exp_budget)
  rw [show Real.exp t - 1 + step N * X = (Real.exp t - 1 - t) + (t + step N * X) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hz ht).trans_eq (by ring))

end Fine

end

end ProperPlex.Central
