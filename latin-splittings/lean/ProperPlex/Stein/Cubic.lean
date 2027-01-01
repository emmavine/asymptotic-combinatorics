module

public import ProperPlex.Stein.Equation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

namespace Box

variable (B : Box Ω J)

theorem char_deriv (x t : ℝ) :
    HasDerivAt (fun s : ℝ => char (s * x)) (I * (x * char (t * x))) t := by
  have hh := ((((hasDerivAt_id' t).mul_const x).ofReal_comp).mul_const I).cexp
  convert hh using 1
  all_goals simp only [one_mul,char]
  ring

theorem T_deriv (t : ℝ) : HasDerivAt (fun s => B.T s 1) (I * B.T t B.F) t := by
  simp only [T,E,Pi.one_apply,ofReal_one,one_mul,Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro ω _
  rw [mul_left_comm I]
  exact (char_deriv _ _).const_mul _

def mult (t : ℝ) : ℝ := Real.exp (B.rate * t^2 / 2)

theorem mult_deriv (t : ℝ) :
    HasDerivAt (fun s => (B.mult s : ℂ)) ((B.mult t * (B.rate * t) : ℝ) : ℂ) t := by
  have hh := (((((hasDerivAt_id' t).pow 2).const_mul B.rate).div_const 2).exp).ofReal_comp
  convert hh using 1
  all_goals simp only [mult,Pi.pow_apply]
  push_cast
  ring

theorem combined_deriv (t : ℝ) :
    HasDerivAt (fun s => (B.mult s : ℂ) * B.T s 1)
      ((B.mult t : ℂ) * (I * (B.T t B.F - t * I * ((B.rate : ℂ) * B.T t 1)))) t := by
  convert (B.mult_deriv t).mul (B.T_deriv t) using 1
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem mult_bound {C : ℝ} (hc : |B.rate| ≤ C) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    B.mult t ≤ Real.exp C := by
  rw [mult,Real.exp_le_exp]
  have hC := (abs_nonneg _).trans hc
  have hh : B.rate * t^2 ≤ C * 1 := by
    exact mul_le_mul ((le_abs_self _).trans hc) (by nlinarith) (sq_nonneg _) hC
  linarith

end Box

theorem cubic_int {C : ℝ} (h : Bounds B L u v) (hc : |B.rate| ≤ C)
    (ib : ∀ t, 0 ≤ t → t ≤ 1 → Relations B u t) :
    ‖(B.mult 1 : ℂ) * B.T 1 1 - 1‖ ≤
      Real.exp C * (Fintype.card J * (75*L^2*u^5)) := by
  have he : (B.mult 0 : ℂ) * B.T 0 1 = 1 := by simp [Box.mult]
  rw [← he]
  apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s => (B.mult s : ℂ) * B.T s 1)
    (fun s _ => (B.combined_deriv s).hasDerivWithinAt)
  intro x hx
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs, norm_I,one_mul,
    abs_of_pos (show 0 < B.mult x from Real.exp_pos _)]
  exact mul_le_mul (B.mult_bound hc hx.1 hx.2.le) (equation (ib x hx.1 hx.2.le) h hx.1 hx.2.le)
    (norm_nonneg _) (Real.exp_pos _).le

theorem cubic_positive {C : ℝ} (h : Bounds B L u v) (hc : |B.rate| ≤ C)
    (ib : ∀ t, 0 ≤ t → t ≤ 1 → Relations B u t)
    (he : Real.exp C * (Fintype.card J * (75*L^2*u^5)) ≤ 1/2) :
    (1/2) / Real.exp C ≤ (B.T 1 1).re := by
  have hp := (cubic_int h hc ib).trans he
  have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans hp)).1
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hl
  have hh : 1/2 ≤ (B.T 1 1).re * B.mult 1 := by linarith
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  apply hh.trans
  have hr : 0 < (B.T 1 1).re * B.mult 1 := by linarith
  have hr' : 0 < (B.T 1 1).re :=
    (mul_pos_iff_of_pos_right (show 0 < B.mult 1 from Real.exp_pos _)).mp hr
  exact mul_le_mul_of_nonneg_left (B.mult_bound hc zero_le_one le_rfl) hr'.le

end

end ProperPlex.Stein
