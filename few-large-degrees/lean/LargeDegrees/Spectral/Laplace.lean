module

public import LargeDegrees.Spectral.Bessel

@[expose] public section

/-!
# The bound of `V`

A Gaussian integral over `ℂ` linearises `|m|²`; Fubini gives an integral of `(e^{-κ(1+r²)/2} arcI(κ r))^N`, `r = |w|`, and
`pt` bounds this function by `√(2π/κ) e^{46/(15κ)} e^{-κ(1-r)²/8}`.
-/

namespace LargeDegrees.Spectral

open Finset BoundedDegree BoundedDegree.Local MeasureTheory Set
open scoped Classical Real

noncomputable section

variable {N : ℕ}

/-- The Gaussian linearisation. -/
lemma gauss_lin {b : ℝ} (hb : 0 < b) (c : ℝ) (w : ℂ) :
    ∫ v : ℂ, Real.exp (-b * ‖v‖ ^ 2 + c * inner ℝ w v) = π / b * Real.exp (c ^ 2 * ‖w‖ ^ 2 / (4 * b)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (b : ℂ)) (by simpa using hb) (c : ℂ) w
  rw [Complex.finrank_real_complex] at h
  have h1 : ((π : ℂ) / b) ^ (((2 : ℕ) : ℂ) / 2) = ((π / b : ℝ) : ℂ) := by
    rw [show (((2 : ℕ) : ℂ) / 2) = 1 by norm_num, Complex.cpow_one]; push_cast; rfl
  rw [h1] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast at h ⊢
  exact h

/-! ## The pointwise bound -/

lemma small_r {k : ℝ} (hk : 40 ≤ k) : 2 * π * Real.exp (-(3 * k / 32)) ≤ √(2 * π / k) := by
  have hπ := Real.pi_pos
  have hk0 : 0 < k := by linarith
  refine Real.le_sqrt_of_sq_le ?_
  set y : ℝ := 3 * k / 16 with hy
  have hy7 : 15 / 2 ≤ y := by rw [hy]; linarith
  have h1 := Real.pow_div_factorial_le_exp y (by linarith) 7
  have h2 : (15 / 2 : ℝ) ^ 6 * y ≤ y ^ 7 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15 / 2) hy7 6
    calc _ ≤ y ^ 6 * y := mul_le_mul_of_nonneg_right this (by linarith)
      _ = _ := by ring
  have h3 : 2 * π * k ≤ Real.exp y := by
    refine le_trans ?_ h1
    rw [show ((Nat.factorial 7 : ℕ) : ℝ) = 5040 by norm_num [Nat.factorial], le_div_iff₀ (by norm_num)]
    refine le_trans ?_ h2
    have hk' : k = 16 / 3 * y := by rw [hy]; ring
    rw [hk']
    have := Real.pi_lt_d4
    nlinarith
  have e1 : (2 * π * Real.exp (-(3 * k / 32))) ^ 2 = (2 * π) ^ 2 * (Real.exp y)⁻¹ := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 2; rw [hy]; push_cast; ring
  rw [e1, le_div_iff₀ hk0]
  have hE := Real.exp_pos y
  calc (2 * π) ^ 2 * (Real.exp y)⁻¹ * k = 2 * π * ((2 * π * k) * (Real.exp y)⁻¹) := by ring
    _ ≤ 2 * π * (Real.exp y * (Real.exp y)⁻¹) := by gcongr
    _ = 2 * π := by rw [mul_inv_cancel₀ hE.ne', mul_one]

lemma inv_sqrt_le {r : ℝ} (hr : 1 / 2 ≤ r) : (√r)⁻¹ ≤ Real.exp |1 - r| := by
  have hr0 : 0 < r := by linarith
  have h1 : -|1 - r| ≤ Real.log (√r) := by
    rw [Real.log_sqrt hr0.le]
    have h2 := Real.one_sub_inv_le_log_of_pos hr0
    rcases le_total r 1 with h | h
    · rw [abs_of_nonneg (by linarith)]
      have h3 : r⁻¹ ≤ 2 := by rw [inv_le_comm₀ hr0 two_pos]; linarith
      have h4 : 1 - r⁻¹ = -((1 - r) * r⁻¹) := by field_simp; ring
      have h5 : (1 - r) * r⁻¹ ≤ (1 - r) * 2 := mul_le_mul_of_nonneg_left h3 (by linarith)
      linarith
    · have := Real.log_nonneg h
      have := abs_nonneg (1 - r)
      linarith
  have h6 := Real.exp_le_exp.2 h1
  rw [Real.exp_log (Real.sqrt_pos.2 hr0), Real.exp_neg] at h6
  exact inv_le_of_inv_le₀ (Real.exp_pos _) h6

/-- **Pointwise bound.** -/
lemma pt {k r : ℝ} (hk : 40 ≤ k) (hr : 0 ≤ r) :
    Real.exp (-(k / 2 * (1 + r ^ 2))) * arcI (k * r)
      ≤ √(2 * π / k) * Real.exp (46 / 15 / k) * Real.exp (-(k / 8 * (1 - r) ^ 2)) := by
  have hπ := Real.pi_pos
  have hk0 : 0 < k := by linarith
  have hS : 0 ≤ √(2 * π / k) := Real.sqrt_nonneg _
  rcases lt_or_ge r (1 / 2) with h | h
  · have h1 := arcI_le (k * r) (by positivity)
    have h2 := small_r hk
    have h3 : (1 : ℝ) ≤ Real.exp (46 / 15 / k) := Real.one_le_exp (by positivity)
    have h4 : Real.exp (-(k / 2 * (1 + r ^ 2))) * Real.exp (k * r)
        ≤ Real.exp (-(3 * k / 32)) * Real.exp (-(k / 8 * (1 - r) ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (1 / 4 : ℝ) ≤ (1 - r) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this hk0.le
      nlinarith
    have hE := Real.exp_pos (-(k / 8 * (1 - r) ^ 2))
    calc _ ≤ Real.exp (-(k / 2 * (1 + r ^ 2))) * (2 * π * Real.exp (k * r)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 2 * π * (Real.exp (-(k / 2 * (1 + r ^ 2))) * Real.exp (k * r)) := by ring
      _ ≤ 2 * π * (Real.exp (-(3 * k / 32)) * Real.exp (-(k / 8 * (1 - r) ^ 2))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * π * Real.exp (-(3 * k / 32)) * 1 * Real.exp (-(k / 8 * (1 - r) ^ 2)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hE.le
          exact mul_le_mul h2 h3 zero_le_one hS
  · have hr0 : 0 < r := by linarith
    have hkr : 0 < k * r := by positivity
    have h1 := arcI_le_sqrt hkr
    have h2 := inv_sqrt_le h
    have e1 : √(2 * π / (k * r)) = √(2 * π / k) * (√r)⁻¹ := by
      rw [← div_div, Real.sqrt_div (by positivity)]; rfl
    have h3 : 1 + 6 / 5 / (k * r) ≤ Real.exp (12 / 5 / k) := by
      have h4 : 6 / 5 / (k * r) ≤ 12 / 5 / k := by
        rw [div_le_div_iff₀ hkr hk0]
        have := mul_le_mul_of_nonneg_left h hk0.le
        linarith
      linarith [Real.add_one_le_exp (12 / 5 / k)]
    have h5 : √(2 * π / (k * r)) * (1 + 6 / 5 / (k * r))
        ≤ √(2 * π / k) * Real.exp |1 - r| * Real.exp (12 / 5 / k) := by
      rw [e1]
      refine mul_le_mul (mul_le_mul_of_nonneg_left h2 hS) h3 (by positivity) (by positivity)
    have h6 : Real.exp (-(k / 2 * (1 + r ^ 2))) * Real.exp (k * r) * Real.exp |1 - r| * Real.exp (12 / 5 / k)
        ≤ Real.exp (46 / 15 / k) * Real.exp (-(k / 8 * (1 - r) ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e2 : 46 / 15 / k - 12 / 5 / k = 2 / 3 / k := by ring
      have e3 : 3 * k / 8 * (|1 - r| - 4 / (3 * k)) ^ 2 = 3 * k / 8 * (1 - r) ^ 2 - |1 - r| + 2 / 3 / k := by
        rw [sub_sq, sq_abs]; field_simp; ring
      have h7 : 0 ≤ 3 * k / 8 * (|1 - r| - 4 / (3 * k)) ^ 2 := by positivity
      rw [e3] at h7
      nlinarith
    calc _ ≤ Real.exp (-(k / 2 * (1 + r ^ 2))) * (Real.exp (k * r) *
            (√(2 * π / k) * Real.exp |1 - r| * Real.exp (12 / 5 / k))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le)) (Real.exp_pos _).le
      _ = √(2 * π / k) * (Real.exp (-(k / 2 * (1 + r ^ 2))) * Real.exp (k * r) * Real.exp |1 - r|
            * Real.exp (12 / 5 / k)) := by ring
      _ ≤ √(2 * π / k) * (Real.exp (46 / 15 / k) * Real.exp (-(k / 8 * (1 - r) ^ 2))) :=
          mul_le_mul_of_nonneg_left h6 hS
      _ = _ := by ring

/-! ## The radial integral -/

lemma radial {B : ℝ} (hB : 0 < B) :
    Integrable (fun v : ℂ => Real.exp (-(B * (1 - ‖v‖) ^ 2))) ∧
      ∫ v : ℂ, Real.exp (-(B * (1 - ‖v‖) ^ 2)) ≤ 2 * π * (Real.exp (1 / (2 * B)) * √(2 * π / B)) := by
  have hπ := Real.pi_pos
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have i1 : Integrable fun y : ℝ => Real.exp (1 / (2 * B)) * Real.exp (-(B / 2) * (y - 1) ^ 2) :=
    ((integrable_exp_neg_mul_sq (b := B / 2) (by positivity)).comp_sub_right 1).const_mul _
  have hpt : ∀ y : ℝ, 0 < y → y * Real.exp (-(B * (1 - y) ^ 2))
      ≤ Real.exp (1 / (2 * B)) * Real.exp (-(B / 2) * (y - 1) ^ 2) := by
    intro y hy
    have h1 : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : B / 2 * ((y - 1) - 1 / B) ^ 2 = B / 2 * (y - 1) ^ 2 - (y - 1) + 1 / (2 * B) := by
      field_simp; ring
    have h2 : 0 ≤ B / 2 * ((y - 1) - 1 / B) ^ 2 := by positivity
    rw [e] at h2
    nlinarith
  have i2 : IntegrableOn (fun y : ℝ => y * Real.exp (-(B * (1 - y) ^ 2))) (Ioi 0) := by
    refine Integrable.mono' i1.integrableOn (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
    have hy' : 0 < y := hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt y hy'
  constructor
  · have h := (integrable_fun_norm_addHaar (volume : Measure ℂ) (f := fun y : ℝ => Real.exp (-(B * (1 - y) ^ 2)))).2
    refine h ?_
    rw [hdim]
    simpa using i2
  · have h := integral_fun_norm_addHaar (volume : Measure ℂ) (fun y : ℝ => Real.exp (-(B * (1 - y) ^ 2)))
    rw [h, hdim]
    have hball : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by
      rw [Measure.real, Complex.volume_ball]; simp
    rw [hball]
    simp only [show 2 - 1 = 1 by norm_num, pow_one, smul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hπ.le) two_pos.le
    calc ∫ y in Ioi (0 : ℝ), y * Real.exp (-(B * (1 - y) ^ 2))
        ≤ ∫ y in Ioi (0 : ℝ), Real.exp (1 / (2 * B)) * Real.exp (-(B / 2) * (y - 1) ^ 2) :=
          setIntegral_mono_on i2 i1.integrableOn measurableSet_Ioi hpt
      _ ≤ ∫ y : ℝ, Real.exp (1 / (2 * B)) * Real.exp (-(B / 2) * (y - 1) ^ 2) :=
          setIntegral_le_integral i1 (Filter.Eventually.of_forall fun y => by
            show (0 : ℝ) ≤ _
            positivity)
      _ = _ := by
          rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(B / 2) * y ^ 2)) 1,
            integral_gaussian]
          congr 2; field_simp

/-! ## Fubini -/

/-- The integrand on the product of the torus and the plane. -/
def Fk (k : ℝ) (v : ℂ) (φ : ℝ) : ℝ := Real.exp (-(k / 2 * (1 + ‖v‖ ^ 2))) * Real.exp (k * inner ℝ (circ φ) v)

lemma prod_Fk (k : ℝ) (v : ℂ) (φ : Fin N → ℝ) :
    ∏ u, Fk k v (φ u) = Real.exp (-(k * N / 2)) *
      Real.exp (-(k * N / 2) * ‖v‖ ^ 2 + k * inner ℝ (∑ u, circ (φ u)) v) := by
  unfold Fk
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_sum, ← mul_sum,
    ← sum_inner, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma continuous_prod_Fk (k : ℝ) :
    Continuous fun p : (Fin N → ℝ) × ℂ => ∏ u, Fk k p.2 (p.1 u) := by
  refine continuous_finsetProd _ fun u _ => ?_
  unfold Fk
  have h : Continuous fun p : (Fin N → ℝ) × ℂ => circ (p.1 u) :=
    continuous_circ.comp ((continuous_apply u).comp continuous_fst)
  have h2 : Continuous fun p : (Fin N → ℝ) × ℂ => inner ℝ (circ (p.1 u)) p.2 := h.inner continuous_snd
  fun_prop

lemma prod_Fk_le {k : ℝ} (hk : 0 ≤ k) (v : ℂ) (φ : Fin N → ℝ) :
    ∏ u, Fk k v (φ u) ≤ Real.exp (-(k * N / 2 * (1 - ‖v‖) ^ 2)) := by
  rw [prod_Fk, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : inner ℝ (∑ u, circ (φ u)) v ≤ N * ‖v‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_sum_circ_le φ) (norm_nonneg _))
  have h2 := mul_le_mul_of_nonneg_left h1 hk
  linarith [show k * N / 2 * (1 - ‖v‖) ^ 2 = k * N / 2 + k * N / 2 * ‖v‖ ^ 2 - k * (N * ‖v‖) by ring]

lemma prod_Fk_nonneg (k : ℝ) (v : ℂ) (φ : Fin N → ℝ) : 0 ≤ ∏ u, Fk k v (φ u) :=
  prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

lemma integrable_prod_Fk (hN : 0 < N) {k : ℝ} (hk : 0 < k) :
    Integrable (fun p : (Fin N → ℝ) × ℂ => ∏ u, Fk k p.2 (p.1 u)) ((torus N).prod volume) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := (integrable_const (μ := torus N) (1 : ℝ)).mul_prod (radial (B := k * N / 2) (by positivity)).1
  refine h1.mono' (continuous_prod_Fk k).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (prod_Fk_nonneg _ _ _), one_mul]
  exact prod_Fk_le hk.le _ _

/-- `∫ e^{-(κ/2)(N - |M|²/N)}` over the torus as an integral over the plane. -/
lemma torus_eq_plane (hN : 0 < N) {k : ℝ} (hk : 0 < k) :
    ∫ φ, Real.exp (-(k / 2 * (N - ‖∑ v, circ (φ v)‖ ^ 2 / N))) ∂torus N
      = k * N / (2 * π) * ∫ v : ℂ, (Real.exp (-(k / 2 * (1 + ‖v‖ ^ 2))) * arcI (k * ‖v‖)) ^ N := by
  have hπ := Real.pi_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ φ : Fin N → ℝ, Real.exp (-(k / 2 * (N - ‖∑ v, circ (φ v)‖ ^ 2 / N)))
      = k * N / (2 * π) * ∫ v : ℂ, ∏ u, Fk k v (φ u) := by
    intro φ
    simp only [prod_Fk]
    rw [integral_const_mul, gauss_lin (b := k * N / 2) (by positivity)]
    have e1 : k ^ 2 * ‖∑ u, circ (φ u)‖ ^ 2 / (4 * (k * N / 2)) = k / 2 * (‖∑ u, circ (φ u)‖ ^ 2 / N) := by
      field_simp; ring
    have e2 : -(k / 2 * (N - ‖∑ v, circ (φ v)‖ ^ 2 / N))
        = -(k * N / 2) + k / 2 * (‖∑ v, circ (φ v)‖ ^ 2 / N) := by ring
    rw [e1, e2, Real.exp_add]
    field_simp
  simp only [h1]
  rw [integral_const_mul, integral_integral_swap (integrable_prod_Fk hN hk)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only
  rw [integral_fintype_prod_eq_pow (𝕜 := ℝ) (fun φ => Fk k v φ), Fintype.card_fin]
  congr 1
  unfold Fk
  rw [integral_const_mul, int_arc]

/-- **The bound of `V`.** -/
theorem Vt_le (hN : 0 < N) {k : ℝ} (hk : 40 ≤ k) :
    Vt N k ≤ √(16 * π) * √(k * N) * Real.exp (4 / (k * N) + 46 / 15 * (N / k)) * ((√(2 * π * k))⁻¹) ^ N := by
  have hπ := Real.pi_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk0 : 0 < k := by linarith
  have h2π : (0 : ℝ) < (2 * π) ^ N := by positivity
  set A : ℝ := √(2 * π / k) * Real.exp (46 / 15 / k) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨i1, h1⟩ := radial (B := k * N / 8) (by positivity)
  have h2 : ∫ v : ℂ, (Real.exp (-(k / 2 * (1 + ‖v‖ ^ 2))) * arcI (k * ‖v‖)) ^ N
      ≤ A ^ N * (2 * π * (Real.exp (1 / (2 * (k * N / 8))) * √(2 * π / (k * N / 8)))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (pow_nonneg hA0 N))
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => ?_) (i1.const_mul _)
      (Filter.Eventually.of_forall fun v => ?_)
    · exact pow_nonneg (mul_nonneg (Real.exp_pos _).le (arcI_nonneg _)) N
    · refine (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (arcI_nonneg _)) (pt hk (norm_nonneg v)) N).trans ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      refine le_of_eq ?_
      simp only
      congr 2; ring
  rw [Vt, torus_eq_plane hN hk0]
  have h3 : ((2 * π) ^ N)⁻¹ * (k * N / (2 * π) *
      ∫ v : ℂ, (Real.exp (-(k / 2 * (1 + ‖v‖ ^ 2))) * arcI (k * ‖v‖)) ^ N)
      ≤ ((2 * π) ^ N)⁻¹ * (k * N / (2 * π) *
        (A ^ N * (2 * π * (Real.exp (1 / (2 * (k * N / 8))) * √(2 * π / (k * N / 8)))))) := by
    gcongr
  refine h3.trans (le_of_eq ?_)
  have e1 : A ^ N = √(2 * π / k) ^ N * Real.exp (46 / 15 * (N / k)) := by
    rw [hA, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have e2 : √(2 * π / k) = 2 * π * (√(2 * π * k))⁻¹ := by
    have : 2 * π / k = (2 * π) ^ 2 * (2 * π * k)⁻¹ := by field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_inv]
  have e3 : √(2 * π / (k * N / 8)) = √(16 * π) * √(k * N) * (k * N)⁻¹ := by
    have : 2 * π / (k * N / 8) = 16 * π * (k * N) * ((k * N)⁻¹) ^ 2 := by field_simp; norm_num
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have e4 : 1 / (2 * (k * N / 8)) = 4 / (k * N) := by field_simp; norm_num
  rw [e1, e2, e3, e4, mul_pow (2 * π), Real.exp_add]
  generalize (√(2 * π * k))⁻¹ = S
  field_simp

end

end LargeDegrees.Spectral
