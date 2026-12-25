module

public import LargeDegrees.Spectral.Fourier

@[expose] public section

/-!
# The one-site integral

`arcI x = ∫_{-π}^{π} e^{x cos θ} dθ` (`= 2π I₀(x)`): `arcI x ≤ 2π e^x` and `arcI x ≤ e^x √(2π/x) (1 + 6/(5x))`.
-/

namespace LargeDegrees.Spectral

open Finset BoundedDegree BoundedDegree.Local MeasureTheory Set
open scoped Classical Real

noncomputable section

def arcI (x : ℝ) : ℝ := ∫ θ in (-π)..π, Real.exp (x * Real.cos θ)

lemma arcI_nonneg (x : ℝ) : 0 ≤ arcI x :=
  intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => (Real.exp_pos _).le

/-- The integral over one period of `e^{κ Re (conj z w)}`. -/
lemma int_arc (k : ℝ) (w : ℂ) : ∫ φ, Real.exp (k * inner ℝ (circ φ) w) ∂arc = arcI (k * ‖w‖) := by
  have h1 : ∀ φ : ℝ, inner ℝ (circ φ) w = ‖w‖ * Real.cos (φ - Complex.arg w) := by
    intro φ
    have h2 : (circ φ).re = Real.cos φ := by rw [circ, Complex.exp_ofReal_mul_I_re]
    have h3 : (circ φ).im = Real.sin φ := by rw [circ, Complex.exp_ofReal_mul_I_im]
    have h4 := Complex.norm_mul_cos_arg w
    have h5 := Complex.norm_mul_sin_arg w
    rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, h2, h3, Real.cos_sub]
    rw [← h4, ← h5]; ring
  have hper : Function.Periodic (fun θ : ℝ => Real.exp (k * ‖w‖ * Real.cos θ)) (2 * π) := fun θ => by
    simp only [Real.cos_add_two_pi]
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  simp only [h1, arc]
  rw [← intervalIntegral.integral_of_le h2π]
  have h6 : ∀ φ : ℝ, Real.exp (k * (‖w‖ * Real.cos (φ - Complex.arg w)))
      = (fun θ : ℝ => Real.exp (k * ‖w‖ * Real.cos θ)) (φ - Complex.arg w) := fun φ => by
    simp only [mul_assoc]
  simp only [h6]
  rw [intervalIntegral.integral_comp_sub_right (fun θ : ℝ => Real.exp (k * ‖w‖ * Real.cos θ)) (Complex.arg w)]
  have h7 := hper.intervalIntegral_add_eq (0 - Complex.arg w) (-π)
  rw [show 0 - Complex.arg w + 2 * π = 2 * π - Complex.arg w by ring, show -π + 2 * π = π by ring] at h7
  rw [h7]; rfl

lemma arcI_le (x : ℝ) (hx : 0 ≤ x) : arcI x ≤ 2 * π * Real.exp x := by
  have hπ := Real.pi_pos
  have h := intervalIntegral.integral_mono_on (a := -π) (b := π) (μ := volume)
    (f := fun θ => Real.exp (x * Real.cos θ)) (g := fun _ => Real.exp x) (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    fun θ _ => Real.exp_le_exp.2 (mul_le_of_le_one_right hx (Real.cos_le_one θ))
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- `∫ x⁴ e^{-b x²} = (3/4) √(π/b) / b²`. -/
lemma gauss4 {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 4 * Real.exp (-b * x ^ 2)) ∧
      ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) = 3 / 4 * √(π / b) / b ^ 2 := by
  constructor
  · have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := 4) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · have h1 := integral_comp_abs (f := fun x : ℝ => x ^ 4 * Real.exp (-b * x ^ 2))
    have h2 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => by
      rw [show 4 = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
    simp only [sq_abs, h2] at h1
    rw [h1]
    have h3 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 4) (b := b) two_pos (by norm_num) hb
    have h4 : ∫ x in Ioi (0 : ℝ), x ^ 4 * Real.exp (-b * x ^ 2)
        = ∫ x in Ioi (0 : ℝ), x ^ (4 : ℝ) * Real.exp (-b * x ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_two]
    rw [h4, h3]
    have hG : Real.Gamma ((4 + 1) / 2) = 3 / 4 * √π := by
      rw [show ((4 : ℝ) + 1) / 2 = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hp : b ^ (-((4 : ℝ) + 1) / 2) = (√b)⁻¹ * (b ^ 2)⁻¹ := by
      rw [show -((4 : ℝ) + 1) / 2 = -(1 / 2) + -(2 : ℝ) by norm_num, Real.rpow_add hb, Real.rpow_neg hb.le,
        Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow, Real.rpow_two]
    rw [hG, hp, Real.sqrt_div Real.pi_pos.le]
    ring

lemma one_sub_cos_ge {θ : ℝ} (h : |θ| ≤ π) : θ ^ 2 / 2 - θ ^ 4 / 24 ≤ 1 - Real.cos θ := by
  wlog h0 : 0 ≤ θ with H
  · have := H (θ := -θ) (by rwa [abs_neg]) (by linarith)
    rw [Real.cos_neg] at this
    linarith [show (-θ) ^ 2 = θ ^ 2 by ring, show (-θ) ^ 4 = θ ^ 4 by ring]
  rcases h0.eq_or_lt with rfl | h0
  · simp
  rw [abs_of_pos h0] at h
  have h1 := Real.sin_gt_sub_cube (x := θ / 2) (by linarith)
  have hπ := Real.pi_lt_four
  have h2 : 0 ≤ θ / 2 - (θ / 2) ^ 3 / 6 := by
    have : θ / 2 - (θ / 2) ^ 3 / 6 = θ / 2 * (1 - θ ^ 2 / 24) := by ring
    rw [this]
    refine mul_nonneg (by linarith) ?_
    nlinarith
  have h3 := pow_le_pow_left₀ h2 h1.le 2
  have h4 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub]; ring_nf
  rw [h4]
  have h5 : θ ^ 2 / 2 - θ ^ 4 / 24 + θ ^ 6 / 1152 = 2 * (θ / 2 - (θ / 2) ^ 3 / 6) ^ 2 := by ring
  have h6 : 0 ≤ θ ^ 6 / 1152 := by positivity
  linarith

/-- **The Laplace bound of the one-site integral.** -/
theorem arcI_le_sqrt {x : ℝ} (hx : 0 < x) : arcI x ≤ Real.exp x * (√(2 * π / x) * (1 + 6 / 5 / x)) := by
  have hπ := Real.pi_pos
  set b : ℝ := 2 * x / π ^ 2 with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨g1, g2⟩ := gauss4 hb0
  have i1 : Integrable fun θ : ℝ => Real.exp (-(x / 2) * θ ^ 2) := integrable_exp_neg_mul_sq (by positivity)
  have i2 : Integrable fun θ : ℝ => Real.exp (-(x / 2) * θ ^ 2) + x / 24 * (θ ^ 4 * Real.exp (-b * θ ^ 2)) :=
    i1.add (g1.const_mul _)
  have hpt : ∀ θ ∈ Ioc (-π) π, Real.exp (x * Real.cos θ)
      ≤ Real.exp x * (Real.exp (-(x / 2) * θ ^ 2) + x / 24 * (θ ^ 4 * Real.exp (-b * θ ^ 2))) := by
    intro θ hθ
    have habs : |θ| ≤ π := abs_le.2 ⟨hθ.1.le, hθ.2⟩
    have h1 := one_sub_cos_ge habs
    have h2 := Real.cos_le_one_sub_mul_cos_sq habs
    have e1 : Real.exp (x * Real.cos θ) = Real.exp x * Real.exp (-(x * (1 - Real.cos θ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    set y : ℝ := x * (θ ^ 2 / 2 - (1 - Real.cos θ)) with hy
    have e2 : Real.exp (-(x / 2) * θ ^ 2) = Real.exp (-(x * (1 - Real.cos θ))) * Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; rw [hy]; ring
    have h3 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have h4 : y ≤ x / 24 * θ ^ 4 := by
      rw [hy]
      have := mul_le_mul_of_nonneg_left h1 hx.le
      linarith
    have h5 : Real.exp (-(x * (1 - Real.cos θ))) ≤ Real.exp (-b * θ ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left h2 hx.le
      have e : b * θ ^ 2 = x * (2 / π ^ 2 * θ ^ 2) := by rw [hb]; ring
      linarith
    have hE := Real.exp_pos (-(x * (1 - Real.cos θ)))
    have h6 : 0 ≤ x / 24 * θ ^ 4 := by positivity
    calc Real.exp (-(x * (1 - Real.cos θ)))
        = Real.exp (-(x * (1 - Real.cos θ))) * (1 - y) + y * Real.exp (-(x * (1 - Real.cos θ))) := by ring
      _ ≤ Real.exp (-(x * (1 - Real.cos θ))) * Real.exp (-y)
          + x / 24 * θ ^ 4 * Real.exp (-(x * (1 - Real.cos θ))) :=
          add_le_add (mul_le_mul_of_nonneg_left h3 hE.le) (mul_le_mul_of_nonneg_right h4 hE.le)
      _ ≤ Real.exp (-(x / 2) * θ ^ 2) + x / 24 * θ ^ 4 * Real.exp (-b * θ ^ 2) := by
          rw [← e2]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h5 h6)
      _ = _ := by ring
  have hle : -π ≤ π := by linarith
  have h1 : arcI x ≤ ∫ θ : ℝ,
      Real.exp x * (Real.exp (-(x / 2) * θ ^ 2) + x / 24 * (θ ^ 4 * Real.exp (-b * θ ^ 2))) := by
    rw [arcI, intervalIntegral.integral_of_le hle]
    refine (setIntegral_mono_on ?_ (i2.const_mul _).integrableOn measurableSet_Ioc hpt).trans
      (setIntegral_le_integral (i2.const_mul _) (Filter.Eventually.of_forall fun θ => ?_))
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    · show (0 : ℝ) ≤ _
      positivity
  refine h1.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [integral_add i1 (g1.const_mul _), integral_const_mul, g2, integral_gaussian]
  have e1 : π / (x / 2) = 2 * π / x := by field_simp
  have e2 : √(π / b) = π / 2 * √(2 * π / x) := by
    have : π / b = (π / 2) ^ 2 * (2 * π / x) := by rw [hb]; field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [e1, e2]
  have hπ5 : π ^ 5 ≤ 1536 / 5 := by
    have h := pow_le_pow_left₀ hπ.le Real.pi_lt_d4.le 5
    refine h.trans (by norm_num)
  have hS : 0 ≤ √(2 * π / x) := Real.sqrt_nonneg _
  have e3 : x / 24 * (3 / 4 * (π / 2 * √(2 * π / x)) / b ^ 2) = √(2 * π / x) * (π ^ 5 / 256 / x) := by
    rw [hb]; field_simp; norm_num
  rw [e3, mul_add, mul_one]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hS)
  refine div_le_div_of_nonneg_right ?_ hx.le
  linarith

end

end LargeDegrees.Spectral
