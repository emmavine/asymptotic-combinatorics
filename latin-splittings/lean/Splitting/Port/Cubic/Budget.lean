module

/- Adapted from ProperPlex/Cubic/Budget.lean of the library ProperPlex. -/

public import Splitting.Port.Linear.Main

@[expose] public section

namespace ProperPlex.Central
open Finset

noncomputable section

open Window

namespace Fine

variable {N R P m : ℝ} (h : Fine N R P)
include h

theorem width_bound : 96*width N R ≤ 16/R^6 := by
  have hn := h.n_pos
  have hr := h.r_pos
  unfold width
  field_simp
  have hx : 96*R^8 ≤ Real.sqrt N := by
    apply le_trans _ (h.pow_le_sqrt 9 (by decide))
    rw [pow_succ' R 8]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.large]) (by positivity)
  linarith only [hx,Real.sqrt_nonneg N]

theorem width_cube : N * R^2 * (96 * width N R)^3 ≤ 1/R^2 := by
  have hn := h.n_pos
  have hr := h.r_pos
  have he : N * R^2 * (96 * width N R)^3 = 96^3 * R^8 / Real.sqrt N := by
    rw [mul_pow,show width N R ^ 3 = width N R ^ 2 * width N R by ring,h.width_sq,width]
    field_simp
  rw [he]
  have hu : 96^3 * R^10 ≤ Real.sqrt N := by
    apply le_trans _ (h.pow_le_sqrt 11 (by decide))
    rw [pow_succ' R 10]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.high]) (by positivity)
  field_simp
  linarith only [hu]

theorem width_fifth : N^2 * (96 * width N R)^5 ≤ 1/R^2 := by
  have hn := h.n_pos
  have hr := h.r_pos
  have he : N^2 * (96 * width N R)^5 = 96^5 * R^10 / Real.sqrt N := by
    rw [mul_pow,show width N R ^ 5 = (width N R ^ 2)^2 * width N R by ring,h.width_sq,width]
    field_simp
  rw [he]
  have hu : 96^5 * R^12 ≤ Real.sqrt N := by
    apply le_trans _ (h.pow_le_sqrt 14 (by decide))
    rw [show (14:ℕ) = 2+12 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [h.high]) (by positivity)
  field_simp
  linarith only [hu]

theorem linear_budget (hm : m ≤ R) : 8*m/N^10 ≤ 1/R := by
  have hn := h.n_pos
  have hr := h.r_pos
  field_simp
  calc
    _ ≤ 8*R*R := by gcongr
    _ ≤ R^3 := by nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [h.large] : 8 ≤ R) (sq_nonneg R)]
    _ ≤ _ := (h.pow_le 3 (by decide)).trans (le_self_pow₀ h.n_one (by decide))

end Fine

end

end ProperPlex.Central
