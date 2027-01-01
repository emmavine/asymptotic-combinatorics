module

public import ProperPlex.Window.Base

@[expose] public section

namespace ProperPlex.Window
open Finset

noncomputable section

open Stein
variable {Ω J : Type} [Fintype J] {L R N : ℝ} {B : Box Ω J}

namespace Ready

variable (h : Ready N R L)
include h

theorem steps (hj : (Fintype.card J : ℝ) ≤ L*N^2) :
    StepSize J (step N) (slack N) (radius N R) := by
  refine ⟨h.step_pos,h.step_le,?_,h.radius_le,h.radius_pos.le⟩
  have hn := h.n_pos
  have hl := h.pos
  have hr := h.r_pos
  have h₁ : 1 + (Fintype.card J : ℝ) ≤ 2*L*N^2 := by
    have := one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ h.n_one (n := 2))
    linarith
  rw [h.radius_six,slack]
  field_simp
  calc
    _ ≤ 10000*(2*L*N^2) := by gcongr
    _ = 20000 * L * N^2 := by ring
    _ ≤ R^2 * R * N^2 := by
      gcongr
      · nlinarith only [h.large]
      · exact h.bound
    _ = N^2 * R^3 := by ring
    _ ≤ _ := by
      have := h.n_one
      have := h.r_one
      gcongr <;> norm_num

theorem cost_bound (hj : (Fintype.card J : ℝ) ≤ L*N^2) :
    (Fintype.card J : ℝ) * (15*L*(L/N)^2) ≤ cost L := by
  have hl := h.pos
  have hn := h.n_pos
  apply (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 15*L*(L/N)^2)).trans_eq
  unfold cost
  field_simp

theorem cubic_bound (hj : (Fintype.card J : ℝ) ≤ L*N^2) :
    Real.exp (cost L) * (Fintype.card J * (75*L^2*(radius N R)^5)) ≤ 1/2 := by
  have hl := h.pos
  have hn := h.n_pos
  have hr := h.r_pos
  have he : N^2*(radius N R)^5 = R^15 / Real.sqrt N := by
    rw [show (radius N R)^5 = ((radius N R)^2)^2 * radius N R by ring,
      h.radius_sq, radius]
    field_simp
  calc
    _ ≤ Real.exp (cost L) * ((L*N^2) * (75*L^2*(radius N R)^5)) := by
      have := h.radius_pos; gcongr
    _ = 75 * Real.exp (cost L) * L^3 * (N^2*(radius N R)^5) := by ring
    _ ≤ (requirement L / 2) * (R^15 / Real.sqrt N) := by
      rw [he,requirement,show 200 * Real.exp (cost L) * L^3 / 2 =
        100 * Real.exp (cost L) * L^3 by ring]
      gcongr; norm_num
    _ ≤ R / 2 * (R^15 / Real.sqrt N) := by gcongr; exact h.need
    _ = (R^16 / Real.sqrt N) / 2 := by ring
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right
        (div_le_one_of_le₀ (h.pow_le_sqrt 16 (by decide)) (Real.sqrt_nonneg _)) (by norm_num)

end Ready

end

end ProperPlex.Window
