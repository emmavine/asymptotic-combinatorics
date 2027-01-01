module

/- Adapted from ProperPlex/Move/Fine.lean of the library ProperPlex. -/

public import Splitting.Port.Envelope.Main

@[expose] public section

namespace ProperPlex.Central
open Finset

noncomputable section

open Window

structure Fine (N R P : ℝ) : Prop extends Growth N R where
  high : 100000000 ≤ R
  mesh : N^100 ≤ P

namespace Fine

variable {N R P : ℝ} (h : Fine N R P)
include h

theorem pos : 0 < P := (pow_pos h.n_pos _).trans_le h.mesh

theorem n_big : 100000000 ≤ N := h.high.trans h.r_le

theorem small : 1000*step N ≤ 1 := by
  rw [step,← mul_div_assoc, mul_one,div_le_one (by have := h.n_pos; positivity)]
  exact h.large.trans (h.r_le.trans (le_self_pow₀ h.n_one (by decide)))

theorem width_lower : 1/N ≤ width N R := by
  have hn := h.n_pos
  have hh : Real.sqrt N ≤ N := (Real.sqrt_le_iff).mpr
    ⟨hn.le,le_self_pow₀ h.n_one (by decide)⟩
  apply (one_div_le_one_div_of_le (by positivity : 0 < Real.sqrt N) hh).trans
  exact div_le_div_of_nonneg_right (one_le_pow₀ h.r_one) (Real.sqrt_nonneg _)

theorem width_upper : 96*width N R ≤ 1/16 := by
  unfold width
  rw [← mul_div_assoc,div_le_iff₀ (by have := h.n_pos; positivity)]
  have he := mul_le_mul_of_nonneg_right h.high (sq_nonneg R)
  have hz : R * R^2 ≤ Real.sqrt N := by
    rw [← pow_succ']
    exact h.pow_le_sqrt _ (by decide)
  linarith only [he,hz,sq_nonneg R]

theorem half_width : 2*step N ≤ width N R/2 := by
  have hn := h.n_pos
  have hr := h.n_one
  apply le_trans _ (div_le_div_of_nonneg_right h.width_lower (by norm_num : (0:ℝ) ≤ 2))
  unfold step
  field_simp
  have : 4 ≤ N^29 := (by linarith only [h.n_big] : 4 ≤ N).trans (le_self_pow₀ hr (by decide))
  linarith

theorem cost : 100*N^2/P ≤ step N * slack N := by
  have hn := h.n_pos
  have hp := h.pos
  have hr := h.n_one
  rw [step,slack]
  field_simp
  apply le_trans _ h.mesh
  calc
    _ ≤ N * N^52 := by
      have hh : 100 ≤ N := by linarith only [h.n_big]
      exact mul_le_mul_of_nonneg_right hh (pow_nonneg hn.le 52)
    _ = N^53 := by ring
    _ ≤ _ := pow_le_pow_right₀ hr (by decide)

theorem rounding : 48/P ≤ step N * slack N := by
  apply le_trans _ h.cost
  apply div_le_div_of_nonneg_right _ h.pos.le
  linarith only [one_le_pow₀ h.n_one (n := 2)]

theorem substep : 1/P ≤ step N := by
  exact one_div_le_one_div_of_le (pow_pos h.n_pos _)
    ((pow_le_pow_right₀ h.n_one (by decide : 30 ≤ 100)).trans h.mesh)

theorem boundary : 1/N^100 ≤ step N * (radius N R^6/2) := by
  have hn := h.n_pos
  have hr := h.n_one
  rw [h.radius_six,step]
  field_simp
  have h2 : 2 ≤ N^67 := (by linarith only [h.n_big] : 2 ≤ N).trans (le_self_pow₀ hr (by decide))
  have hz := le_mul_of_one_le_right (pow_nonneg hn.le 67) (one_le_pow₀ h.r_one (n := 18))
  nlinarith only [h2,hz]

end Fine

end

end ProperPlex.Central
