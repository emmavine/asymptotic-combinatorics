module

public import LargeDegrees.Box.PropBTail
public import LargeDegrees.Box.Rest
public import LargeDegrees.Generic.McD

@[expose] public section

/-!
# Proposition B: the integral over the box is `exp Ξ` up to `N^(-1/5)`

`box_estimate` is the estimate for one host with explicit error terms: bounded differences for `V`
(`Generic.gaussian_box_cexp_sub_le`), the phase (`Generic.phase_sq`), and `V ≈ f₄` in the mean. `propB_of` puts in the
sizes, with `y = N^(1/1000)`.
-/

namespace LargeDegrees.Box

open MeasureTheory Matrix Finset BoundedDegree LargeDegrees.Spectral LargeDegrees.Constants LargeDegrees.Imported
  ProbabilityTheory
open scoped Real

noncomputable section

open scoped Classical

variable {N s d : ℕ} {H : SimpleGraph (Fin N)}

/-- The measure of the complement of the box. -/
def pc (N : ℕ) : ℝ := (std (Fin N)).real (boxC N)ᶜ

lemma pc_nonneg (N : ℕ) : 0 ≤ pc N := measureReal_nonneg

lemma real_boxC : (std (Fin N)).real (boxC N) = 1 - pc N := by
  rw [pc, probReal_compl_eq_one_sub measurableSet_box_std]; ring

/-- The mean of `V` over the box is close to `E f₄`. -/
lemma mean_V (hH : H ∈ regs N s) (D : Diag H s) (n : Num N s d) (hrow : ∀ a : Fin N, ∑ b, |Tm H s a b| ≤ 3)
    (hr : 6 * Msz N / √(LL s d * s) ≤ 1) (hp : pc N ≤ 1 / 2) :
    ‖((std (Fin N)).real (boxC N))⁻¹ • ∫ g in boxC N, Vbox H s d g ∂std (Fin N)
        - ((∫ g, f4 H s d g ∂std (Fin N) : ℝ) : ℂ)‖
      ≤ 2 * (s * N / 2 * (1 / 15 * LL s d * (6 * Msz N / √(LL s d * s)) ^ 5)
        + N / (LL s d * s) * (N * pc N + 105 / N) / 16 + pc N * |∫ g, f4 H s d g ∂std (Fin N)|) := by
  have hP := real_boxC (N := N)
  have p0 := pc_nonneg N
  set P := (std (Fin N)).real (boxC N)
  set F := ∫ g, f4 H s d g ∂std (Fin N) with hF
  set η := s * N / 2 * (1 / 15 * LL s d * (6 * Msz N / √(LL s d * s)) ^ 5)
  set T := ∫ g in (boxC N)ᶜ, f4 H s d g ∂std (Fin N) with hTdef
  have hT : |T| ≤ N / (LL s d * s) * (N * pc N + 105 / N) / 16 := abs_tail_f4 hH D n
  have P0 : 1 / 2 ≤ P := by linarith
  have η0 : 0 ≤ η := by
    have := n.L0
    have : 0 ≤ Msz N := Msz_nonneg N
    positivity
  have bd : ∀ g ∈ boxC N, ‖Vbox H s d g - (f4 H s d g : ℂ)‖ ≤ η := fun g hg => Vbox_sub_f4 hH n hrow hr hg
  have mf : Measurable fun g => (f4 H s d g : ℂ) := Complex.measurable_ofReal.comp continuous_f4.measurable
  have i1 : IntegrableOn (fun g => Vbox H s d g - (f4 H s d g : ℂ)) (boxC N) (std (Fin N)) := by
    refine Integrable.of_bound (measurable_Vsum.sub mf).aestronglyMeasurable η ?_
    exact ae_restrict_of_forall_mem measurableSet_box_std bd
  have i2 : IntegrableOn (fun g => (f4 H s d g : ℂ)) (boxC N) (std (Fin N)) := integrable_f4.ofReal.integrableOn
  have e1 : ∫ g in boxC N, Vbox H s d g ∂std (Fin N)
      = ∫ g in boxC N, (Vbox H s d g - (f4 H s d g : ℂ)) ∂std (Fin N) + ((F - T : ℝ) : ℂ) := by
    have h1 : ∫ g in boxC N, f4 H s d g ∂std (Fin N) = F - T := by
      rw [hF, hTdef, ← integral_add_compl measurableSet_box_std integrable_f4]; ring
    rw [← h1, ← integral_complex_ofReal, ← integral_add i1 i2]
    exact integral_congr_ae (ae_of_all _ fun g => by simp)
  set J := ∫ g in boxC N, (Vbox H s d g - (f4 H s d g : ℂ)) ∂std (Fin N)
  have hJ : ‖J‖ ≤ η := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := std (Fin N)) (measure_lt_top _ (boxC N)) bd
    have : P ≤ 1 := by linarith
    exact h.trans (mul_le_of_le_one_right η0 this)
  have Pc : (P : ℂ) ≠ 0 := by exact_mod_cast (show P ≠ 0 by linarith)
  have e2 : P⁻¹ • ∫ g in boxC N, Vbox H s d g ∂std (Fin N) - (F : ℂ)
      = ((P⁻¹ : ℝ) : ℂ) * (J + ((pc N * F - T : ℝ) : ℂ)) := by
    rw [e1, Complex.real_smul, show pc N = 1 - P by linarith]
    push_cast
    field_simp
    ring
  rw [e2, norm_mul, Complex.norm_of_nonneg (inv_nonneg.2 (by linarith))]
  have hi : P⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  refine mul_le_mul hi ?_ (norm_nonneg _) zero_le_two
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h3 : |pc N * F - T| ≤ pc N * |F| + |T| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg p0]
  linarith

/-- The estimate for one host. -/
theorem box_estimate (hH : H ∈ regs N s) (D : Diag H s) (n : Num N s d) (hrow : ∀ a : Fin N, ∑ b, |Tm H s a b| ≤ 3)
    (hr : 6 * Msz N / √(LL s d * s) ≤ 1) (hp : pc N ≤ 1 / 2) {τ c η : ℝ}
    (hα : ∀ a : Fin N, |Fc H s d a a a| ≤ τ) (hβ : ∀ a : Fin N, |3 * ∑ b ∈ univ.erase a, Fc H s d a b b| ≤ τ)
    (hc : ∀ (a : Fin N) (g g' : Fin N → ℝ), g ∈ boxC N → g' ∈ boxC N → (∀ b, b ≠ a → g b = g' b) →
      ‖Vbox H s d g - Vbox H s d g'‖ ≤ c) (hS : N * c ^ 2 ≤ 1)
    (hη : 2 * (s * N / 2 * (1 / 15 * LL s d * (6 * Msz N / √(LL s d * s)) ^ 5)
        + N / (LL s d * s) * (N * pc N + 105 / N) / 16 + pc N * |∫ g, f4 H s d g ∂std (Fin N)|) ≤ η) (hη1 : η ≤ 1) :
    ‖boxInt H s d - (Real.exp (Xi H s d) : ℂ)‖
      ≤ Real.exp (∫ g, f4 H s d g ∂std (Fin N)) * (3 * (2 * √(N * c ^ 2) + pc N
        + (√(6 * Generic.offSq (Fc H s d)) + 6 * Generic.offSq (Fc H s d) / 2 + 680 * N * τ ^ 4)) + 2 * η) := by
  have M0 : 0 < Msz N := Real.rpow_pos_of_pos n.N0 _
  have p0 := pc_nonneg N
  have hF := Fc_symm H s d
  have hm := (mean_V hH D n hrow hr hp).trans hη
  have hX := Xi_eq_std D n
  have ph := Generic.phase_sq hF hα hβ
  rw [Generic.integral_rest_sq hF, Fintype.card_fin] at ph
  simp_rw [cubic_Fc] at ph
  set ε := √(6 * Generic.offSq (Fc H s d)) + 6 * Generic.offSq (Fc H s d) / 2 + 680 * N * τ ^ 4
  set F := ∫ g, f4 H s d g ∂std (Fin N)
  set W := ∫ g, Phi3 H s d g ^ 2 ∂std (Fin N) with hW
  have W0 : 0 ≤ W := integral_nonneg fun g => sq_nonneg _
  set u : (Fin N → ℝ) → ℂ := fun g => Complex.exp (Phi3 H s d g * Complex.I) with hu
  have cu : Continuous u := by
    have := continuous_Phi3 (H := H) (s := s) (d := d)
    fun_prop
  have nu : ∀ g, ‖u g‖ = 1 := fun g => Complex.norm_exp_ofReal_mul_I _
  set m : ℂ := ((std (Fin N)).real (boxC N))⁻¹ • ∫ g in boxC N, Vbox H s d g ∂std (Fin N) with hmdef
  -- the real part
  have hS' : ∑ _a : Fin N, c ^ 2 = N * c ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have b1 := Generic.gaussian_box_cexp_sub_le (ι := Fin N) M0 (V := Vbox H s d) (u := u) measurable_Vsum cu.measurable
    (fun g => (nu g).le) (c := fun _ => c) (fun a g g' hg hg' h => hc a g g' hg hg' h) (by rw [hS']; exact hS)
    (m := m) hmdef
  rw [hS'] at b1
  have b1' : ‖boxInt H s d - Complex.exp m * ∫ g in boxC N, u g ∂std (Fin N)‖
      ≤ ‖Complex.exp m‖ * (2 * √(N * c ^ 2)) := by
    have e : boxInt H s d = ∫ g in boxC N, u g * Complex.exp (Vbox H s d g) ∂std (Fin N) := by
      unfold boxInt
      exact integral_congr_ae (ae_of_all _ fun g => Complex.exp_add _ _)
    rw [e]
    refine le_trans b1 ?_
    have hP1 : (std (Fin N)).real (boxC N) ≤ 1 := by rw [real_boxC]; linarith
    exact mul_le_of_le_one_left (by positivity) hP1
  -- the phase over the box
  have b2 : ‖∫ g in boxC N, u g ∂std (Fin N) - ∫ g, u g ∂std (Fin N)‖ ≤ pc N := by
    have iu : Integrable u (std (Fin N)) :=
      Integrable.of_bound cu.aestronglyMeasurable 1 (ae_of_all _ fun g => (nu g).le)
    rw [← integral_add_compl measurableSet_box_std iu, sub_add_cancel_left, norm_neg]
    have h := norm_setIntegral_le_of_norm_le_const (μ := std (Fin N)) (measure_lt_top _ (boxC N)ᶜ)
      (f := u) (C := 1) fun g _ => (nu g).le
    rwa [one_mul] at h
  -- the exponentials
  have hmF : ‖Complex.exp m - Complex.exp F‖ ≤ Real.exp F * (2 * η) := by
    have e : Complex.exp m - Complex.exp F = Complex.exp F * (Complex.exp (m - F) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; ring
    rw [e, norm_mul, ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact (Complex.norm_exp_sub_one_le (hm.trans hη1)).trans (by linarith)
  have hm3 : ‖Complex.exp m‖ ≤ Real.exp F * 3 := by
    have h : ‖Complex.exp m‖ ≤ ‖Complex.exp m - Complex.exp F‖ + ‖Complex.exp (F : ℂ)‖ := by
      simpa using norm_add_le (Complex.exp m - Complex.exp F) (Complex.exp (F : ℂ))
    rw [← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.ofReal_exp] at h
    have := mul_le_mul_of_nonneg_left hη1 (Real.exp_pos F).le
    linarith
  have hw1 : ‖(Real.exp (-W / 2) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; linarith
  have eX : (Real.exp (Xi H s d) : ℂ) = Complex.exp F * (Real.exp (-W / 2) : ℂ) := by
    rw [hX, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have split : boxInt H s d - (Real.exp (Xi H s d) : ℂ)
      = (boxInt H s d - Complex.exp m * ∫ g in boxC N, u g ∂std (Fin N))
        + Complex.exp m * ((∫ g in boxC N, u g ∂std (Fin N) - ∫ g, u g ∂std (Fin N))
          + (∫ g, u g ∂std (Fin N) - (Real.exp (-W / 2) : ℂ)))
        + (Complex.exp m - Complex.exp F) * (Real.exp (-W / 2) : ℂ) := by
    rw [eX]; ring
  have t2 : ‖Complex.exp m * ((∫ g in boxC N, u g ∂std (Fin N) - ∫ g, u g ∂std (Fin N))
      + (∫ g, u g ∂std (Fin N) - (Real.exp (-W / 2) : ℂ)))‖ ≤ ‖Complex.exp m‖ * (pc N + ε) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add b2 ph)) (norm_nonneg _)
  have t3 : ‖(Complex.exp m - Complex.exp F) * (Real.exp (-W / 2) : ℂ)‖ ≤ Real.exp F * (2 * η) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw1).trans hmF
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans ph
  have q0 : 0 ≤ 2 * √(N * c ^ 2) + (pc N + ε) := by positivity
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b1' t2)) t3).trans ?_)
  have := mul_le_mul_of_nonneg_right hm3 q0
  linarith

/-! ### The sizes -/

set_option maxRecDepth 20000 in
/-- All the error terms in powers of `t = N^(-1/1000)`; `X = Λs`, `L = Λ`. -/
lemma sizes_arith {t y Nr X r L M K p R τ c F sr : ℝ} (hy : 400 ≤ y) (hty : t * y = 1) (hN : Nr = y ^ 1000)
    (hM : M = y ^ 25) (hX : y ^ 999 ≤ X) (hr : 0 < r) (hrr : r * r = X) (hL : L * sr = X)
    (hK : K ≤ y) (hp0 : 0 ≤ p) (hp : p ≤ Nr * K / M ^ 160) (hR0 : 0 ≤ R) (hR : R ≤ t ^ 500) (hτ : τ = 4 / r)
    (hc : c = 40000 * M ^ 4 / X) (hF : |F| ≤ y) :
    p ≤ 1 / 2 ∧ Nr * c ^ 2 ≤ 1 ∧
    2 * (sr * Nr / 2 * (1 / 15 * L * (6 * M / r) ^ 5) + Nr / X * (Nr * p + 105 / Nr) / 16 + p * |F|) ≤ t ^ 370 ∧
    t ^ 370 ≤ 1 ∧
    y * (3 * (2 * √(Nr * c ^ 2) + p + (√R + R / 2 + 680 * Nr * τ ^ 4)) + 2 * t ^ 370) ≤ t ^ 200 := by
  have y0 : 0 < y := by linarith
  have t0 : 0 < t := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h y0.le
    linarith
  have t400 : 400 * t ≤ 1 := by nlinarith
  have t1 : t ≤ 1 := by linarith
  have tp : ∀ a b : ℕ, b ≤ a → t ^ a ≤ t ^ b := fun a b h => pow_le_pow_of_le_one t0.le t1 h
  have yt : ∀ a b : ℕ, y ^ a * t ^ (a + b) = t ^ b := fun a b => by
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm y t, hty, one_pow, one_mul]
  have tpos : ∀ a : ℕ, 0 < t ^ a := fun a => pow_pos t0 a
  -- a constant costs one or more powers of `t`
  have c1 : ∀ a : ℕ, 400 * t ^ (a + 1) ≤ t ^ a := fun a => by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left t400 (tpos a).le
    linarith
  have X0 : 0 < X := lt_of_lt_of_le (pow_pos y0 _) hX
  have N0 : 0 < Nr := by rw [hN]; exact pow_pos y0 _
  have M0 : 0 < M := by rw [hM]; exact pow_pos y0 _
  have Xi1 : 1 / X ≤ t ^ 999 := by
    rw [div_le_iff₀ X0]
    have h := mul_le_mul_of_nonneg_left hX (tpos 999).le
    rwa [← mul_pow, hty, one_pow] at h
  have ri : 1 / r ≤ t ^ 499 := by
    have h1 : y ^ 499 ≤ r := by
      refine le_of_sq_le_sq ?_ hr.le |>.trans le_rfl
      rw [← pow_mul, pow_two r, hrr]
      exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hX
    rw [div_le_iff₀ hr]
    have h := mul_le_mul_of_nonneg_left h1 (tpos 499).le
    rwa [← mul_pow, hty, one_pow] at h
  have ri0 : 0 < 1 / r := one_div_pos.2 hr
  have Xi0 : 0 < 1 / X := one_div_pos.2 X0
  -- `p`
  have hp' : p ≤ t ^ 2999 := by
    have e : Nr * K / M ^ 160 = K * t ^ 3000 := by
      rw [div_eq_iff (pow_pos M0 _).ne', hN, hM, ← pow_mul]
      have := yt 1000 3000
      have h2 := yt 4000 0
      norm_num at this h2
      calc y ^ 1000 * K = K * y ^ 1000 * (y ^ 4000 * t ^ 4000) := by rw [h2]; ring
        _ = K * (y ^ 1000 * t ^ 4000) * y ^ 4000 := by ring
        _ = _ := by rw [this]
    rw [e] at hp
    have h3 : ∀ a b : ℕ, a = b + 1 → K * t ^ a ≤ t ^ b := fun a b hab => by
      have h4 := yt 1 b
      rw [pow_one, add_comm 1 b, ← hab] at h4
      rw [← h4]
      exact mul_le_mul_of_nonneg_right hK (tpos a).le
    exact hp.trans (h3 _ _ (by norm_num))
  -- `c`
  have hS : Nr * c ^ 2 ≤ (t ^ 390) ^ 2 := by
    have hc1 : c ≤ 40000 * t ^ 899 := by
      have h := yt 100 899
      norm_num at h
      rw [hc, hM, ← pow_mul, ← h]
      have h2 := mul_le_mul_of_nonneg_left Xi1 (show 0 ≤ 40000 * y ^ 100 by positivity)
      calc 40000 * y ^ (25 * 4) / X = 40000 * y ^ 100 * (1 / X) := by ring
        _ ≤ _ := h2
        _ = _ := by ring
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    have h1 : c ≤ t ^ 896 := by
      have a := c1 896; have b := c1 897; have d := c1 898
      norm_num at a b d
      have := tpos 899
      linarith
    have h2 := pow_le_pow_left₀ hc0 h1 2
    have h3 := yt 1000 792
    norm_num at h3
    calc Nr * c ^ 2 ≤ y ^ 1000 * (t ^ 896) ^ 2 := by rw [hN]; exact mul_le_mul_of_nonneg_left h2 (pow_pos y0 _).le
      _ = t ^ 792 := by rw [← pow_mul, h3]
      _ ≤ (t ^ 390) ^ 2 := by rw [← pow_mul]; exact tp _ _ (by norm_num)
  have hS1 : √(Nr * c ^ 2) ≤ t ^ 390 := (Real.sqrt_le_sqrt hS).trans (le_of_eq (Real.sqrt_sq (tpos _).le))
  -- the mean of `V`
  have m1 : sr * Nr / 2 * (1 / 15 * L * (6 * M / r) ^ 5) ≤ t ^ 372 := by
    have e : sr * Nr / 2 * (1 / 15 * L * (6 * M / r) ^ 5) = 1296 / 5 * (Nr * M ^ 5) * ((1 / X) * (1 / r)) := by
      have r5 : r ^ 5 = X * X * r := by rw [← hrr]; ring
      rw [div_pow, r5, ← hL]
      have : L * sr ≠ 0 := by rw [hL]; exact X0.ne'
      have h1 : L ≠ 0 := left_ne_zero_of_mul this
      have h2 : sr ≠ 0 := right_ne_zero_of_mul this
      have := hr.ne'
      field_simp
      ring
    have h1 : (1 / X) * (1 / r) ≤ t ^ 1498 := by
      refine (mul_le_mul Xi1 ri ri0.le (tpos _).le).trans (le_of_eq ?_)
      rw [← pow_add]
    have h2 : Nr * M ^ 5 = y ^ 1125 := by rw [hN, hM, ← pow_mul, ← pow_add]
    have h3 := yt 1125 373
    norm_num at h3
    rw [e, h2]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have a := c1 372
    norm_num at a
    have := tpos 373
    calc 1296 / 5 * y ^ 1125 * t ^ 1498 = 1296 / 5 * (y ^ 1125 * t ^ 1498) := by ring
      _ = 1296 / 5 * t ^ 373 := by rw [h3]
      _ ≤ _ := by linarith
  have NX : Nr / X ≤ y := by
    have h := yt 1000 0
    have h' := mul_le_mul_of_nonneg_left Xi1 N0.le
    calc Nr / X = Nr * (1 / X) := by ring
      _ ≤ _ := h'
      _ = y * (y ^ 999 * t ^ 999) := by rw [hN]; ring
      _ = y := by rw [← mul_pow, mul_comm y t, hty, one_pow, mul_one]
  have Ni : 1 / Nr = t ^ 1000 := by
    rw [hN, div_eq_iff (pow_pos y0 _).ne', ← mul_pow, hty, one_pow]
  have m2 : Nr / X * (Nr * p + 105 / Nr) / 16 ≤ t ^ 990 := by
    have h1 : Nr * p ≤ t ^ 1999 := by
      have h := yt 1000 1999
      norm_num at h
      rw [← h, hN]
      exact mul_le_mul_of_nonneg_left hp' (pow_pos y0 _).le
    have h2 : 105 / Nr = 105 * t ^ 1000 := by rw [← Ni]; ring
    have h3 := tp 1999 1000 (by norm_num)
    have h4 : Nr * p + 105 / Nr ≤ 106 * t ^ 1000 := by rw [h2]; linarith
    have h5 : 0 ≤ Nr * p + 105 / Nr := by positivity
    have h6 := mul_le_mul NX h4 h5 y0.le
    have h7 := yt 1 999
    norm_num at h7
    have h8 := tp 998 990 (by norm_num)
    have a := c1 998
    norm_num at a
    have := tpos 999
    have e : y * (106 * t ^ 1000) = 106 * t ^ 999 := by rw [← h7]; ring
    rw [e] at h6
    linarith
  have m3 : p * |F| ≤ t ^ 990 := by
    have h := mul_le_mul hp' hF (abs_nonneg _) (tpos _).le
    have h7 := yt 1 2998
    norm_num at h7
    rw [mul_comm _ y, h7] at h
    exact h.trans (tp _ _ (by norm_num))
  -- the fourth powers
  have hτ' : 680 * Nr * τ ^ 4 ≤ t ^ 990 := by
    have e : 680 * Nr * τ ^ 4 = 174080 * Nr * ((1 / X) * (1 / X)) := by
      rw [hτ, div_pow, ← hrr]
      have := hr.ne'
      field_simp
      ring
    have h1 : (1 / X) * (1 / X) ≤ t ^ 1998 := by
      refine (mul_le_mul Xi1 Xi1 Xi0.le (tpos _).le).trans (le_of_eq ?_)
      rw [← pow_add]
    have h3 := yt 1000 998
    norm_num at h3
    rw [e, hN]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have a := c1 997; have b := c1 996; have d := c1 995
    norm_num at a b d
    have := tpos 998
    have h8 := tp 995 990 (by norm_num)
    calc 174080 * y ^ 1000 * t ^ 1998 = 174080 * (y ^ 1000 * t ^ 1998) := by ring
      _ = 174080 * t ^ 998 := by rw [h3]
      _ ≤ _ := by linarith
  have hR1 : √R ≤ t ^ 250 := by
    refine (Real.sqrt_le_sqrt hR).trans (le_of_eq ?_)
    rw [show 500 = 250 * 2 by norm_num, pow_mul]
    exact Real.sqrt_sq (tpos _).le
  have k1 := tp 990 372 (by norm_num)
  have k2 := c1 371
  have k3 := tp 371 370 (by norm_num)
  norm_num at k2
  have p371 := tpos 371
  have p372 := tpos 372
  refine ⟨?_, ?_, ?_, pow_le_one₀ t0.le t1, ?_⟩
  · refine hp'.trans ((tp 2999 1 (by norm_num)).trans ?_)
    rw [pow_one]; linarith
  · exact hS.trans (pow_le_one₀ (tpos _).le (pow_le_one₀ t0.le t1))
  · linarith
  · have a1 := tp 390 250 (by norm_num)
    have a2 := tp 2999 250 (by norm_num)
    have a3 := tp 500 250 (by norm_num)
    have a4 := tp 990 250 (by norm_num)
    have a5 := tp 370 250 (by norm_num)
    have h : 3 * (2 * √(Nr * c ^ 2) + p + (√R + R / 2 + 680 * Nr * τ ^ 4)) + 2 * t ^ 370 ≤ 20 * t ^ 250 := by linarith
    refine (mul_le_mul_of_nonneg_left h y0.le).trans ?_
    have h7 := yt 1 249
    norm_num at h7
    have a := c1 248
    norm_num at a
    have := tpos 249
    have a6 := tp 248 200 (by norm_num)
    calc y * (20 * t ^ 250) = 20 * (y * t ^ 250) := by ring
      _ = 20 * t ^ 249 := by rw [h7]
      _ ≤ _ := by linarith

/-- **Proposition B** from the lemmas of the box. -/
theorem propB_of (hrow : RowBound) (hcoef : CoefBound) (hdiff : DiffBound) : PropB := by
  intro ω hω
  obtain ⟨N₁, h1⟩ := hrow ω hω
  obtain ⟨N₂, h2⟩ := hcoef ω hω
  obtain ⟨N₃, h3⟩ := hdiff ω hω
  obtain ⟨N₄, h4⟩ := rest_strong ω hω
  obtain ⟨K, K0, hK⟩ := exists_tail
  have ev1 : ∀ᶠ N : ℕ in Filter.atTop, K ≤ (N : ℝ) ^ ((1 : ℝ) / 1000) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 1000 by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K
  have ev2 : ∀ᶠ N : ℕ in Filter.atTop, ω N ≤ 1 / 1000 * Real.log N := by
    filter_upwards [hω.isLittleO.bound (show (0 : ℝ) < 1 / 1000 by norm_num),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 0] with N h h0
    replace h0 : 0 ≤ Real.log N := h0
    rwa [Real.norm_of_nonneg (zero_le_one.trans (hω.one_le N)), Real.norm_of_nonneg h0] at h
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [Filter.eventually_ge_atTop N₁, Filter.eventually_ge_atTop N₂, Filter.eventually_ge_atTop N₃,
    Filter.eventually_ge_atTop N₄, eventually_sizes hω, ev1, ev2] with N n1 n2 n3 n4 hsz hKN hωN
  intro s d hsN hd hsd H hH hsp
  have S := (hsz s d hsN hd hsd).1
  have n := S.num
  have hrow' := h1 N n1 s d hsN hd hsd H hH hsp
  have hco := h2 N n2 s d hsN hd hsd H hH hsp
  have hdi := h3 N n3 s d hsN hd hsd H hH hsp
  have hre := h4 N n4 s d hsN hd hsd H hH hsp
  obtain ⟨D⟩ := exists_Diag S hH hsp
  have N0 := n.N0
  have L4 := S.L4
  have Lp := S.Lp
  set y := (N : ℝ) ^ ((1 : ℝ) / 1000) with hy
  have y400 : 400 ≤ y := by linarith
  have y0 : 0 < y := by linarith
  have hNy : (N : ℝ) = y ^ 1000 := by
    rw [hy, ← Real.rpow_mul_natCast N0.le]; norm_num
  have hMy : Msz N = y ^ 25 := by
    rw [hy, Msz, ← Real.rpow_mul_natCast N0.le]; norm_num
  have hpow : ∀ k : ℕ, (y⁻¹) ^ k = (N : ℝ) ^ (-((k : ℝ) / 1000)) := fun k => by
    rw [hy, ← Real.rpow_neg N0.le, ← Real.rpow_mul_natCast N0.le]
    congr 1; ring
  have w1 := hω.one_le N
  have w0 : 0 < ω N := by linarith
  have X0 := n.Ls0
  -- `N / (Λs) ≤ 2 ω`
  have hNX : (N : ℝ) / (LL s d * s) ≤ 2 * ω N := by
    have p : (0 : ℝ) < N / ω N := div_pos N0 w0
    have a : (0 : ℝ) < d := by linarith
    have b : (0 : ℝ) < (s : ℝ) - d := by linarith
    have h := lam_min hd hsd a b
    have s0 := n.s0
    have e : (d : ℝ) * (s - d) / (d + (s - d)) = LL s d * s := by
      rw [show (d : ℝ) + (s - d) = s by ring, LL]; field_simp
    rw [e] at h
    rw [div_le_iff₀ X0]
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * ω N by linarith)
    refine le_trans (le_of_eq ?_) h'
    field_simp
  have hX : y ^ 999 ≤ LL s d * s := by
    rw [div_le_iff₀ X0] at hNX
    have h1 : 2 * ω N ≤ y := by linarith
    have h2 : y ^ 999 * y ≤ LL s d * s * y := by
      rw [← pow_succ, ← hNy]
      refine hNX.trans ?_
      rw [mul_comm (LL s d * s)]
      exact mul_le_mul_of_nonneg_right h1 X0.le
    exact le_of_mul_le_mul_right h2 y0
  have hFb := abs_mean_f4 hH D n
  have hFe : |∫ g, f4 H s d g ∂std (Fin N)| ≤ Real.log N / 1000 := by linarith
  have hexp : Real.exp (∫ g, f4 H s d g ∂std (Fin N)) ≤ y := by
    rw [hy, Real.rpow_def_of_pos N0]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans (hFe.trans (le_of_eq (by ring))))
  have hRe : 6 * Generic.offSq (Fc H s d) ≤ (y⁻¹) ^ 500 := by
    refine le_trans hre (le_of_eq ?_)
    rw [hpow]; norm_num
  have R0 : 0 ≤ 6 * Generic.offSq (Fc H s d) := by
    refine mul_nonneg (by norm_num) (sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => ?_)
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  obtain ⟨a1, a2, a3, a4, a5⟩ := sizes_arith (t := y⁻¹) (sr := s) (L := LL s d) (p := pc N)
    (F := ∫ g, f4 H s d g ∂std (Fin N)) (τ := 4 / √(LL s d * s)) (c := 40000 * Msz N ^ 4 / (LL s d * s))
    y400 (inv_mul_cancel₀ y0.ne') hNy hMy hX (Real.sqrt_pos.2 X0) (Real.mul_self_sqrt X0.le) rfl hKN (pc_nonneg N)
    (hK N (by rw [hMy]; positivity)) R0 hRe rfl rfl (by linarith)
  have main := box_estimate hH D n hrow' (radius_le S) a1 (fun a => (hco a).1) (fun a => (hco a).2) hdi a2 a3 a4
  refine main.trans ((mul_le_mul_of_nonneg_right hexp ?_).trans (a5.trans (le_of_eq ?_)))
  · have := pc_nonneg N
    positivity
  · rw [hpow]; norm_num

/-- **Proposition B.** -/
theorem propB : PropB := propB_of rowBound coefBound diffBound

end

end LargeDegrees.Box
