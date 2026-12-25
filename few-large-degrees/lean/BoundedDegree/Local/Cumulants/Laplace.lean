module

public import Mathlib

@[expose] public section

/-!
# One-dimensional Laplace estimates
-/

namespace BoundedDegree.Lap

open MeasureTheory Set Real Filter
open scoped Topology Nat

/-- `∫ u^{2k} e^{-g u²}`. -/
lemma gauss_moment (k : ℕ) {g : ℝ} (hg : 0 < g) :
    ∫ u : ℝ, u ^ (2 * k) * exp (-g * u ^ 2)
      = g ^ (-((2 * k + 1 : ℝ) / 2)) * Real.Gamma (k + 1 / 2) := by
  have h1 : ∫ u : ℝ, u ^ (2 * k) * exp (-g * u ^ 2)
      = ∫ u : ℝ, (fun t => t ^ (2 * k) * exp (-g * t ^ 2)) |u| := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [pow_mul, sq_abs]
  rw [h1, integral_comp_abs (f := fun t => t ^ (2 * k) * exp (-g * t ^ 2))]
  have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * k : ℕ) : ℝ)) (b := g)
    (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) (2 * k); linarith) hg
  have h3 : ∫ x in Ioi (0 : ℝ), x ^ (2 * k) * exp (-g * x ^ 2)
      = ∫ x in Ioi (0 : ℝ), x ^ ((2 * k : ℕ) : ℝ) * exp (-g * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [rpow_natCast, rpow_two]
  rw [h3, h2]
  have e1 : -(((2 * k : ℕ) : ℝ) + 1) / 2 = -((2 * k + 1 : ℝ) / 2) := by push_cast; ring
  have e2 : (((2 * k : ℕ) : ℝ) + 1) / 2 = k + 1 / 2 := by push_cast; ring
  rw [e1, e2]
  ring

lemma gauss_int (k : ℕ) {g : ℝ} (hg : 0 < g) : Integrable fun u : ℝ => u ^ (2 * k) * exp (-g * u ^ 2) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hg (s := ((2 * k : ℕ) : ℝ))
    (by have := Nat.cast_nonneg (α := ℝ) (2 * k); linarith)
  simpa only [rpow_natCast] using this

lemma g_pow (k : ℕ) {g : ℝ} (hg : 0 < g) :
    g ^ (-((2 * k + 1 : ℝ) / 2)) = (Real.sqrt g)⁻¹ * (g ^ k)⁻¹ := by
  have : -((2 * k + 1 : ℝ) / 2) = -(1 / 2) + -(k : ℝ) := by ring
  rw [this, rpow_add hg, rpow_neg hg.le, rpow_neg hg.le, rpow_natCast, ← sqrt_eq_rpow]

/-- The three moments used. -/
lemma gauss_main {g : ℝ} (hg : 0 < g) (p q : ℝ) :
    ∫ u : ℝ, (1 + p * u ^ 4 + q * u ^ 6) * exp (-g * u ^ 2)
      = Real.sqrt (π / g) * (1 + p * (3 / (4 * g ^ 2)) + q * (15 / (8 * g ^ 3))) := by
  have i0 := gauss_int 0 hg
  have i2 := gauss_int 2 hg
  have i3 := gauss_int 3 hg
  have e : (fun u : ℝ => (1 + p * u ^ 4 + q * u ^ 6) * exp (-g * u ^ 2))
      = fun u => u ^ (2 * 0) * exp (-g * u ^ 2) + p * (u ^ (2 * 2) * exp (-g * u ^ 2))
        + q * (u ^ (2 * 3) * exp (-g * u ^ 2)) := by
    funext u; ring
  have j1 : Integrable fun u : ℝ => u ^ (2 * 0) * exp (-g * u ^ 2)
      + p * (u ^ (2 * 2) * exp (-g * u ^ 2)) := i0.add (i2.const_mul p)
  rw [e, integral_add j1 (i3.const_mul q), integral_add i0 (i2.const_mul p),
    integral_const_mul, integral_const_mul, gauss_moment 0 hg, gauss_moment 2 hg, gauss_moment 3 hg,
    g_pow 0 hg, g_pow 2 hg, g_pow 3 hg, Gamma_nat_add_half, Gamma_nat_add_half, Gamma_nat_add_half,
    sqrt_div pi_pos.le]
  have s0 : Real.sqrt g ≠ 0 := (sqrt_pos.2 hg).ne'
  norm_num [Nat.doubleFactorial]
  field_simp

/-- `(1 + |u|)^n e^{-u²/4}` is integrable. -/
lemma int_weight (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable fun u : ℝ => (1 + |u|) ^ n * exp (-b * u ^ 2) := by
  have h : Integrable fun u : ℝ => (2 : ℝ) ^ (2 * n) * (u ^ (2 * 0) * exp (-b * u ^ 2)
      + u ^ (2 * n) * exp (-b * u ^ 2)) :=
    ((gauss_int 0 hb).add (gauss_int n hb)).const_mul _
  refine h.mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have key : (1 + |u|) ^ n ≤ 2 ^ (2 * n) * (1 + u ^ (2 * n)) := by
    have h1 : (1 + |u|) ^ n ≤ (2 * max 1 |u|) ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ n
      have := le_max_left (1 : ℝ) |u|
      have := le_max_right (1 : ℝ) |u|
      linarith
    have h2 : max 1 |u| ^ n ≤ 1 + u ^ (2 * n) := by
      have h3 : 0 ≤ u ^ (2 * n) := by rw [pow_mul]; positivity
      rcases le_total |u| 1 with h | h
      · rw [max_eq_left h, one_pow]; linarith
      · rw [max_eq_right h]
        have : |u| ^ n ≤ |u| ^ (2 * n) := pow_le_pow_right₀ h (by omega)
        rw [pow_mul |u|, sq_abs, ← pow_mul] at this
        linarith
    refine h1.trans ?_
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) h2 (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right key (exp_pos _).le).trans (le_of_eq ?_)
  ring

/-- `|e^E cosh O - 1 - E - O²/2| ≤ 2E² + O⁴ + |E| O²`. -/
lemma exp_cosh {E O : ℝ} (hE : |E| ≤ 1) (hO : |O| ≤ 1) :
    |exp E * cosh O - 1 - E - O ^ 2 / 2| ≤ 2 * E ^ 2 + O ^ 4 + |E| * O ^ 2 := by
  have hO2 : O ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hO
  have he : |exp O - 1 - O| ≤ O ^ 2 := abs_exp_sub_one_sub_id_le hO
  have he' : |exp (-O) - 1 - -O| ≤ (-O) ^ 2 := abs_exp_sub_one_sub_id_le (by rwa [abs_neg])
  have hc1 : cosh O - 1 ≤ O ^ 2 := by
    rw [cosh_eq]
    have a := (abs_le.1 he).2
    have b := (abs_le.1 he').2
    nlinarith
  have hc0 : 0 ≤ cosh O - 1 := sub_nonneg.2 (one_le_cosh _)
  have hc2 : |cosh O - 1 - O ^ 2 / 2| ≤ O ^ 4 := by
    have h4 := exp_bound hO (n := 4) (by norm_num)
    have h4' := exp_bound (x := -O) (by rwa [abs_neg]) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg] at h4 h4'
    norm_num at h4 h4'
    have p4 : |O| ^ 4 = O ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rw [p4] at h4 h4'
    have p0 : 0 ≤ O ^ 4 := by positivity
    have n3 : (-O) ^ 3 = -O ^ 3 := by ring
    obtain ⟨a1, a2⟩ := abs_le.1 h4
    obtain ⟨b1, b2⟩ := abs_le.1 h4'
    rw [cosh_eq, abs_le]
    constructor <;> nlinarith
  have hx : |exp E - 1 - E| ≤ E ^ 2 := abs_exp_sub_one_sub_id_le hE
  have e : exp E * cosh O - 1 - E - O ^ 2 / 2
      = (exp E - 1 - E) * cosh O + (cosh O - 1 - O ^ 2 / 2) + E * (cosh O - 1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hc2)) ?_)
  · rw [abs_mul, abs_of_pos (cosh_pos O), mul_comm 2]
    exact mul_le_mul hx (by linarith) (cosh_pos O).le (sq_nonneg _)
  · rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)

/-- Symmetrisation of an integral on `[-W, W]`. -/
lemma int_sym (f : ℝ → ℝ) (W : ℝ) (i1 : IntervalIntegrable f volume (-W) W)
    (i2 : IntervalIntegrable (fun u => f (-u)) volume (-W) W) :
    ∫ u in (-W)..W, f u = ∫ u in (-W)..W, (f u + f (-u)) / 2 := by
  have h : ∫ u in (-W)..W, f (-u) = ∫ u in (-W)..W, f u := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add i1 i2, h]
  ring

/-- Gaussian tail. -/
lemma tail_le {W : ℝ} (hW : 0 ≤ W) {f : ℝ → ℝ} (s : Set ℝ) (hs : MeasurableSet s)
    (hsW : ∀ u ∈ s, W ≤ |u|) {n : ℕ} {M : ℝ} (hM : 0 ≤ M) (hf : IntegrableOn f s)
    (hfb : ∀ u ∈ s, |f u| ≤ M * ((1 + |u|) ^ n * exp (-(1 / 2) * u ^ 2))) :
    |∫ u in s, f u| ≤ M * exp (-(W ^ 2 / 4)) * ∫ u : ℝ, (1 + |u|) ^ n * exp (-(1 / 4) * u ^ 2) := by
  have hI := int_weight n (b := 1 / 4) (by norm_num)
  have h1 : |∫ u in s, f u| ≤ ∫ u in s, (M * exp (-(W ^ 2 / 4))) * ((1 + |u|) ^ n * exp (-(1 / 4) * u ^ 2)) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hI.const_mul _).integrableOn ?_
    refine (ae_restrict_mem hs).mono fun u hu => ?_
    rw [Real.norm_eq_abs]
    refine (hfb u hu).trans ?_
    have h2 : exp (-(1 / 2) * u ^ 2) ≤ exp (-(W ^ 2 / 4)) * exp (-(1 / 4) * u ^ 2) := by
      rw [← exp_add, exp_le_exp]
      have := pow_le_pow_left₀ hW (hsW u hu) 2
      rw [sq_abs] at this
      linarith
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hM).trans
      (le_of_eq ?_)
    ring
  refine h1.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_le_integral hI (Eventually.of_forall fun u => by positivity)

/-- The constant `∫ (1+|u|)^n e^{-u²/4}`. -/
noncomputable def Mn (n : ℕ) : ℝ := ∫ u : ℝ, (1 + |u|) ^ n * exp (-(1 / 4) * u ^ 2)

lemma Mn_nonneg (n : ℕ) : 0 ≤ Mn n := integral_nonneg fun u => by positivity

set_option maxHeartbeats 3000000 in
/-- The pointwise expansion on the window. -/
lemma pointwise {C N u s1 α e3 β e4 ru rm τ η P : ℝ} (hC : 1 ≤ C) (hN : 1 ≤ N) (hP : P = 1 + |u|)
    (hs1 : |s1| ≤ C * η) (hη0 : 0 ≤ η) (hη : η ≤ 1) (hτ : 0 ≤ τ) (hτN : 1 / (N * Real.sqrt N) ≤ τ)
    (h1 : η / N ≤ τ) (h2 : η ^ 2 / N ≤ C * τ) (hα : |α| ≤ 1) (hβ : |β| ≤ 1)
    (he3 : |e3| ≤ C * η) (he4 : |e4| ≤ C * η)
    (hru : |ru| ≤ C * |u| ^ 5 / (N * Real.sqrt N)) (hrm : |rm| ≤ C * |u| ^ 5 / (N * Real.sqrt N))
    (hsE : 3 * C * P ^ 5 / N ≤ 1) (hsO : 4 * C ^ 2 * P ^ 5 / Real.sqrt N ≤ 1) :
    |exp ((β + e4) * u ^ 4 / N + (ru + rm) / 2)
        * cosh ((s1 * u + (α + e3) * u ^ 3) / Real.sqrt N + (ru - rm) / 2)
      - (1 + β / N * u ^ 4 + α ^ 2 / (2 * N) * u ^ 6)| ≤ 1000 * C ^ 8 * τ * P ^ 20 := by
  have hN0 : 0 < N := by linarith
  set q := Real.sqrt N with hq
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 hN
  have hq0 : 0 < q := by linarith
  have hqq : q * q = N := Real.mul_self_sqrt hN0.le
  set ρe : ℝ := (ru + rm) / 2 with hρe
  set ρo : ℝ := (ru - rm) / 2 with hρo
  set O1 : ℝ := (s1 * u + (α + e3) * u ^ 3) / q with hO1
  set E : ℝ := (β + e4) * u ^ 4 / N + ρe with hEd
  set O : ℝ := O1 + ρo with hOd
  have hu : |u| ≤ P := by rw [hP]; linarith
  have P1 : 1 ≤ P := by rw [hP]; linarith [abs_nonneg u]
  have P0 : 0 ≤ P := by linarith
  have C0 : 0 ≤ C := by linarith
  have pp : ∀ k, k ≤ 20 → P ^ k ≤ P ^ 20 := fun k hk => pow_le_pow_right₀ P1 hk
  have up : ∀ k, |u| ^ k ≤ P ^ k := fun k => pow_le_pow_left₀ (abs_nonneg _) hu k
  have invN : 1 / (N * N) ≤ τ := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hτN
    refine mul_le_mul_of_nonneg_left ?_ hN0.le
    rw [← hqq]; exact le_mul_of_one_le_left hq0.le hq1
  have hρ : ∀ x : ℝ, |x| ≤ C * |u| ^ 5 / (N * q) → |x| ≤ C * P ^ 5 * (1 / (N * q)) := by
    intro x hx
    refine hx.trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (up 5) C0) (by positivity)
  have hρe' : |ρe| ≤ C * P ^ 5 * (1 / (N * q)) := by
    refine hρ _ ?_
    rw [hρe, abs_div, abs_two]
    have := abs_add_le ru rm
    linarith
  have hρo' : |ρo| ≤ C * P ^ 5 * (1 / (N * q)) := by
    refine hρ _ ?_
    rw [hρo, abs_div, abs_two]
    have := abs_sub ru rm
    linarith
  have h3q : 1 / (N * q) ≤ 1 / N := one_div_le_one_div_of_le hN0 (le_mul_of_one_le_right hN0.le hq1)
  have b3 : |α + e3| ≤ 2 * C := by
    refine (abs_add_le _ _).trans ?_
    have : C * η ≤ C := mul_le_of_le_one_right C0 hη
    linarith
  have b4 : |β + e4| ≤ 2 * C := by
    refine (abs_add_le _ _).trans ?_
    have : C * η ≤ C := mul_le_of_le_one_right C0 hη
    linarith
  have bs : |s1| ≤ C := hs1.trans (mul_le_of_le_one_right C0 hη)
  have hEb : |E| ≤ 3 * C * P ^ 5 / N := by
    refine (abs_add_le _ _).trans ?_
    have a1 : |(β + e4) * u ^ 4 / N| ≤ 2 * C * P ^ 5 / N := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos hN0]
      refine div_le_div_of_nonneg_right (mul_le_mul b4 ((up 4).trans (pow_le_pow_right₀ P1 (by norm_num)))
        (by positivity) (by positivity)) hN0.le
    have a2 : |ρe| ≤ C * P ^ 5 / N := by
      refine hρe'.trans ?_
      rw [div_eq_mul_one_div (C * P ^ 5)]
      exact mul_le_mul_of_nonneg_left h3q (by positivity)
    refine (add_le_add a1 a2).trans (le_of_eq (by ring))
  have hO1b : |O1| ≤ 3 * C * P ^ 3 / q := by
    rw [hO1, abs_div, abs_of_pos hq0]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    have a1 : |s1| * |u| ≤ C * P ^ 3 :=
      mul_le_mul bs (hu.trans (le_self_pow₀ P1 (by norm_num))) (abs_nonneg _) C0
    have a2 : |α + e3| * |u| ^ 3 ≤ 2 * C * P ^ 3 := mul_le_mul b3 (up 3) (by positivity) (by positivity)
    linarith
  have hOb : |O| ≤ 4 * C ^ 2 * P ^ 5 / q := by
    refine (abs_add_le _ _).trans ?_
    have a1 : |O1| ≤ 3 * C ^ 2 * P ^ 5 / q := by
      refine hO1b.trans (div_le_div_of_nonneg_right ?_ hq0.le)
      refine mul_le_mul (mul_le_mul_of_nonneg_left (le_self_pow₀ hC (by norm_num)) (by norm_num))
        (pow_le_pow_right₀ P1 (by norm_num)) (by positivity) (by positivity)
    have a2 : |ρo| ≤ C ^ 2 * P ^ 5 / q := by
      refine hρo'.trans ?_
      rw [div_eq_mul_one_div (C ^ 2 * P ^ 5)]
      refine mul_le_mul (mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by norm_num)) (by positivity))
        (one_div_le_one_div_of_le hq0 ?_) (by positivity) (by positivity)
      exact le_mul_of_one_le_left hq0.le hN
    refine (add_le_add a1 a2).trans (le_of_eq (by ring))
  -- the error terms
  have main := exp_cosh (hEb.trans hsE) (hOb.trans hsO)
  have T1 : E ^ 2 ≤ 9 * C ^ 2 * τ * P ^ 20 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hEb 2
    rw [sq_abs] at this
    refine this.trans ?_
    have e : (3 * C * P ^ 5 / N) ^ 2 = 9 * C ^ 2 * (1 / (N * N)) * P ^ 10 := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left invN (by positivity)) (pp 10 (by norm_num))
      (by positivity) (by positivity)
  have hO2 : O ^ 2 ≤ 16 * C ^ 4 * P ^ 10 / N := by
    have := pow_le_pow_left₀ (abs_nonneg _) hOb 2
    rw [sq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [div_pow, show q ^ 2 = N by rw [pow_two, hqq]]
    ring
  have T3 : |E| * O ^ 2 ≤ 48 * C ^ 5 * τ * P ^ 20 := by
    refine (mul_le_mul hEb hO2 (sq_nonneg _) (by positivity)).trans ?_
    have e : 3 * C * P ^ 5 / N * (16 * C ^ 4 * P ^ 10 / N) = 48 * C ^ 5 * (1 / (N * N)) * P ^ 15 := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left invN (by positivity)) (pp 15 (by norm_num))
      (by positivity) (by positivity)
  have T4 : O ^ 4 ≤ 256 * C ^ 8 * τ * P ^ 20 := by
    have := pow_le_pow_left₀ (sq_nonneg _) hO2 2
    rw [← pow_mul] at this
    refine this.trans ?_
    have e : (16 * C ^ 4 * P ^ 10 / N) ^ 2 = 256 * C ^ 8 * (1 / (N * N)) * P ^ 20 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left invN (by positivity)) (by positivity)
  have hc : ∀ (k m : ℕ), k ≤ 8 → m ≤ 20 → C ^ k * τ * P ^ m ≤ C ^ 8 * τ * P ^ 20 := fun k m hk hm =>
    mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hk) hτ) (pp m hm) (by positivity)
      (by positivity)
  set X : ℝ := C ^ 8 * τ * P ^ 20 with hX
  have X0 : 0 ≤ X := by positivity
  have A1 : |exp E * cosh O - 1 - E - O ^ 2 / 2| ≤ 322 * X := by
    refine main.trans ?_
    have a := hc 2 20 (by norm_num) le_rfl
    have b := hc 5 20 (by norm_num) le_rfl
    linarith
  have B1 : |e4 * u ^ 4 / N| ≤ X := by
    have h3 : |e4 * u ^ 4 / N| ≤ C * τ * P ^ 4 := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos hN0]
      have : |e4| * |u| ^ 4 / N ≤ C * η * P ^ 4 / N :=
        div_le_div_of_nonneg_right (mul_le_mul he4 (up 4) (by positivity) (by positivity)) hN0.le
      refine this.trans ?_
      have e : C * η * P ^ 4 / N = C * (η / N) * P ^ 4 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 C0) (by positivity)
    have := hc 1 4 (by norm_num) (by norm_num)
    rw [pow_one] at this
    exact h3.trans this
  have B2 : |ρe| ≤ X := by
    refine hρe'.trans ?_
    have := hc 1 5 (by norm_num) (by norm_num)
    rw [pow_one] at this
    refine le_trans ?_ this
    have e : C * P ^ 5 * (1 / (N * q)) = C * (1 / (N * q)) * P ^ 5 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτN C0) (by positivity)
  have B3 : |(O ^ 2 - O1 ^ 2) / 2| ≤ 4 * X := by
    have e : (O ^ 2 - O1 ^ 2) / 2 = ρo * (2 * O1 + ρo) / 2 := by rw [hOd]; ring
    have h4 : |ρo| ≤ C * τ * P ^ 5 := by
      refine hρo'.trans ?_
      have e : C * P ^ 5 * (1 / (N * q)) = C * (1 / (N * q)) * P ^ 5 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτN C0) (by positivity)
    have h5 : |2 * O1 + ρo| ≤ 7 * C * P ^ 5 := by
      have a1 : |O1| ≤ 3 * C * P ^ 5 := by
        refine hO1b.trans ((div_le_self (by positivity) hq1).trans ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P1 (by norm_num)) (by positivity)
      have a2 : |ρo| ≤ C * P ^ 5 := by
        refine hρo'.trans (mul_le_of_le_one_right (by positivity) ?_)
        exact (div_le_one (by positivity)).2 (one_le_mul_of_one_le_of_one_le hN hq1)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]
      linarith
    rw [e, abs_div, abs_mul, abs_two]
    have h6 := mul_le_mul h4 h5 (abs_nonneg _) (by positivity)
    have h7 : C * τ * P ^ 5 * (7 * C * P ^ 5) = 7 * (C ^ 2 * τ * P ^ 10) := by ring
    have h8 := hc 2 10 (by norm_num) (by norm_num)
    linarith
  have B4 : |O1 ^ 2 / 2 - α ^ 2 / (2 * N) * u ^ 6| ≤ 5 * X := by
    have e : O1 ^ 2 / 2 - α ^ 2 / (2 * N) * u ^ 6
        = s1 ^ 2 / N * u ^ 2 / 2 + s1 * (α + e3) / N * u ^ 4
          + (2 * α * e3 + e3 ^ 2) / N * u ^ 6 / 2 := by
      rw [hO1, div_pow, show q ^ 2 = N by rw [pow_two, hqq]]
      field_simp
      ring
    have c1 : |s1 ^ 2 / N * u ^ 2 / 2| ≤ X := by
      have a1 : s1 ^ 2 / N ≤ C ^ 3 * τ := by
        have h9 := pow_le_pow_left₀ (abs_nonneg _) hs1 2
        rw [sq_abs] at h9
        refine (div_le_div_of_nonneg_right h9 hN0.le).trans ?_
        rw [mul_pow, mul_div_assoc, show C ^ 3 * τ = C ^ 2 * (C * τ) by ring]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (div_nonneg (sq_nonneg s1) hN0.le), abs_two]
      have a2 := mul_le_mul a1 (up 2) (by positivity) (by positivity)
      have a3 := hc 3 2 (by norm_num) (by norm_num)
      have a4 : 0 ≤ s1 ^ 2 / N * |u| ^ 2 := mul_nonneg (div_nonneg (sq_nonneg _) hN0.le) (by positivity)
      linarith
    have c2 : |s1 * (α + e3) / N * u ^ 4| ≤ 2 * X := by
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos hN0]
      have a1 : |s1| * |α + e3| / N ≤ 2 * C ^ 2 * τ := by
        refine (div_le_div_of_nonneg_right (mul_le_mul hs1 b3 (abs_nonneg _) (by positivity))
          hN0.le).trans ?_
        have e : C * η * (2 * C) / N = 2 * C ^ 2 * (η / N) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have a2 := mul_le_mul a1 (up 4) (by positivity) (by positivity)
      have a3 := hc 2 4 (by norm_num) (by norm_num)
      linarith
    have c3 : |(2 * α * e3 + e3 ^ 2) / N * u ^ 6 / 2| ≤ 2 * X := by
      have a0 : |2 * α * e3 + e3 ^ 2| ≤ 3 * C ^ 2 * η := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_two, abs_pow]
        have x1 : 2 * |α| * |e3| ≤ 2 * (C * η) := by
          refine mul_le_mul ?_ he3 (abs_nonneg _) (by norm_num)
          linarith
        have x2 : |e3| ^ 2 ≤ (C * η) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) he3 2
        have x3 : (C * η) ^ 2 ≤ C ^ 2 * η := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        have x4 : C * η ≤ C ^ 2 * η := mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by norm_num)) hη0
        linarith
      rw [abs_div, abs_mul, abs_div, abs_pow, abs_of_pos hN0, abs_two]
      have a1 : |2 * α * e3 + e3 ^ 2| / N ≤ 3 * C ^ 2 * τ := by
        refine (div_le_div_of_nonneg_right a0 hN0.le).trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have a2 := mul_le_mul a1 (up 6) (by positivity) (by positivity)
      have a3 := hc 2 6 (by norm_num) (by norm_num)
      linarith
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add c1 c2)) c3).trans
      (le_of_eq (by ring)))
  have split : exp E * cosh O - (1 + β / N * u ^ 4 + α ^ 2 / (2 * N) * u ^ 6)
      = (exp E * cosh O - 1 - E - O ^ 2 / 2) + e4 * u ^ 4 / N + ρe + (O ^ 2 - O1 ^ 2) / 2
        + (O1 ^ 2 / 2 - α ^ 2 / (2 * N) * u ^ 6) := by
    rw [hEd]; ring
  have final : 1000 * C ^ 8 * τ * P ^ 20 = 1000 * X := by rw [hX]; ring
  rw [final, split]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add A1 B1)) B2)) B3)) B4).trans ?_
  linarith

end BoundedDegree.Lap
