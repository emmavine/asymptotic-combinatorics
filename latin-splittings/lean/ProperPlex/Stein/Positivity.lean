module

public import ProperPlex.Stein.Variance
public import ProperPlex.Stein.Cubic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

namespace Box

theorem char_sub_one (t : ℝ) : ‖char t - 1‖ ≤ |t| := by
  rw [char, mul_comm,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem char_lip (x y : ℝ) : ‖char x - char y‖ ≤ |x-y| := by
  have he : char x - char y = char y * (char (x-y) - 1) := by
    rw [mul_sub,← char_add,add_sub_cancel,mul_one]
  rw [he,norm_mul,norm_char,one_mul]
  exact char_sub_one _

variable (B : Box Ω J)

theorem tilted_compare (g : Ω → ℝ) :
    ‖B.E (fun ω => char (B.F ω + g ω)) - B.T 1 1‖ ≤ B.avg (fun ω => |g ω|) := by
  simp only [T,E,Pi.one_apply,ofReal_one,one_mul,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro ω hω
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (B.pos ω hω)]
  apply mul_le_mul_of_nonneg_left _ (B.pos ω hω)
  simpa only [add_sub_cancel_left] using char_lip (B.F ω + g ω) (B.F ω)

end Box

theorem box_positive {C : ℝ} (h : Bounds B L u v)
    (ib : ∀ t, 0 ≤ t → t ≤ 1 → Relations B u t)
    (hc : Fintype.card J * (15*L*v^2) ≤ C)
    (he : Real.exp C * (Fintype.card J * (75*L^2*u^5)) ≤ 1/2)
    (c : J → ℝ)
    (hq : (B.mean c)^2 + 2*L*v*(∑ a, c a^2) + (∑ a, |c a|)^2 * (4 * u^6)
      ≤ ((1/4) / Real.exp C)^2) :
    (1/4) / Real.exp C ≤ (B.E fun ω => Box.char (B.F ω + B.quad c ω)).re := by
  have ha := cubic_positive h (h.rate_bound.trans hc) ib he
  have hh := B.avg_abs_le (B.quad c) (by positivity : 0 ≤ (1/4) / Real.exp C)
    ((B.quad_variance (ib _ le_rfl zero_le_one) h c).trans hq)
  have he' := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    ((B.tilted_compare _).trans hh))).1
  rw [Complex.sub_re] at he'
  rw [show (1/2 : ℝ) / Real.exp C = 2 * ((1/4) / Real.exp C) by ring] at ha
  linarith only [ha,he']

end

end ProperPlex.Stein
