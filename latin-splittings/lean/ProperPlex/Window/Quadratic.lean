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

theorem small_gain : 3 * L^2 / R ≤ gain L := by
  have hp := h.pos
  have hn := h.need
  have ht : L^2 ≤ L^3 := pow_le_pow_right₀ h.one (by decide)
  rw [gain,div_le_div_iff₀ h.r_pos (Real.exp_pos _)]
  rw [requirement] at hn
  linarith only [hn,mul_le_mul_of_nonneg_right ht (Real.exp_pos (cost L)).le,
    mul_pos (by positivity : 0 < L^3) (Real.exp_pos (cost L))]

theorem quadratic_bound (c : J → ℝ)
    (hm : |B.mean c| ≤ L/R) (hs : ∑ a, c a^2 ≤ L*R^4)
    (ht : ∑ a, |c a| ≤ L*N*R^2) :
    (B.mean c)^2 + 2*L*(L/N)*(∑ a, c a^2) + (∑ a, |c a|)^2 * (4 * (radius N R)^6)
      ≤ (gain L)^2 := by
  have hn := h.n_pos
  have hr := h.r_pos
  have hl := h.pos
  have hu := h.radius_pos
  have h₁ : 2*L*(L/N)*(L*R^4) ≤ 2*L^4/R^2 := by
    have hh := h.pow_le 6 (by decide)
    have h' := (le_mul_of_one_le_left hn.le h.one)
    field_simp
    linarith only [hh,h']
  have h₂ : (L*N*R^2)^2 * (4 * (radius N R)^6) ≤ 4*L^4/R^2 := by
    rw [h.radius_six]
    have hh := h.pow_le 24 (by decide)
    have h' := (le_mul_of_one_le_left hn.le (one_le_pow₀ h.one (n := 2)))
    field_simp
    linarith only [hh,h']
  have h₃ : (B.mean c)^2 ≤ L^4/R^2 := by
    rw [← sq_abs, show L^4/R^2 = (L^2/R)^2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) (hm.trans
      (div_le_div_of_nonneg_right (le_self_pow₀ h.one (by decide)) hr.le)) _
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h.small_gain 2)
  have hc : 0 ≤ ∑ a, |c a| := sum_nonneg fun _ _ => abs_nonneg _
  have hx := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * L * (L/N))).trans h₁
  have hy := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc ht 2)
    (by positivity : 0 ≤ 4*(radius N R)^6)).trans h₂
  rw [show (3 * L^2 / R)^2 = 9*(L^4/R^2) by ring]
  rw [mul_div_assoc] at hx hy
  linarith only [h₃,hx,hy,show 0 ≤ L^4/R^2 by positivity]

end Ready

end

end ProperPlex.Window
