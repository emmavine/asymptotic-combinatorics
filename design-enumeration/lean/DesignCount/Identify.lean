module

public import DesignCount.Cumulants
public import DesignCount.Limit
public import DesignCount.Moments
public import DesignCount.Coarse

@[expose] public section

/-!
# Identification of the corrections

The Taylor coefficients of the constant of the normal form, multiplied by the powers of the scale, are
the coefficients of the formal logarithm of the series `moments` (`coef_formal`).
-/

namespace DesignCount

open Metric Set Filter Topology Finset MeasureTheory

noncomputable section

variable {t q n k lam : ℕ} {p : ℝ}

/-- The Gaussian integrals of the coefficients. -/
def moment₀ (t q n : ℕ) (p : ℝ) (m : ℕ) : ℂ :=
  ∫ y : Blocks t n → ℝ, Complex.exp (-(1 / 2) * form t q n (up y) (up y)) * term t q n p m (up y)

theorem moment_integrable (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (htq : t < q) (hn : 4 * q ≤ n) (m : ℕ) :
    Integrable fun y : Blocks t n → ℝ =>
      Complex.exp (-(1 / 2) * form t q n (up y) (up y)) * term t q n p m (up y) := by
  have i₁ := model_integrable h₀ h₁ htq hn (m + 1) (z := 1) (by simp)
  have i₂ := model_integrable h₀ h₁ htq hn m (z := 1) (by simp)
  refine (i₁.sub i₂).congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.sub_apply, model, one_pow, mul_one, Finset.sum_range_succ]
  ring

theorem integral_model (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (htq : t < q) (hn : 4 * q ≤ n) (m₀ : ℕ) (z : ℂ) :
    ∫ y : Blocks t n → ℝ, model t q n p m₀ z (up y) =
      ∑ m ∈ Finset.range m₀, moment₀ t q n p m * z ^ m := by
  have e : ∀ y : Blocks t n → ℝ, model t q n p m₀ z (up y) = ∑ m ∈ Finset.range m₀,
      (Complex.exp (-(1 / 2) * form t q n (up y) (up y)) * term t q n p m (up y)) * z ^ m := by
    intro y
    rw [model, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun m _ => (moment_integrable h₀ h₁ htq hn m).mul_const _]
  exact Finset.sum_congr rfl fun m _ => integral_mul_const _ _

/-- The constant is analytic at the origin. -/
theorem logConst_analytic (h₀ : 0 < p) (h₁ : p < 1) (htq : t < q) (hn : 4 * q ≤ n) (hk : 1 ≤ k) :
    AnalyticAt ℂ (logConst t q n k p) 0 := by
  obtain ⟨x, f₁, f₂, f₃, f₄, f₅, hx1, f₆⟩ := ((eventually_ge_atTop (16 * k * (inverseConst t q t *
      (4 * (q.choose t : ℝ) ^ 2)) + 1)).and ((eventually_ge_atTop (rateConst t q k)).and
    ((eventually_ge_atTop
      (2 * (1 + 0) * (64 * (k : ℝ) ^ 2 * inverseConst t q t * (q.choose t : ℝ) ^ 2) + 1)).and
    ((eventually_ge_atTop (4 * (q.choose t : ℝ) + 4 * period' t q + 2)).and
    ((eventually_ge_atTop (4 * (q.choose t : ℝ) ^ 2)).and ((eventually_ge_atTop 1).and
    (eventually_ge_atTop (spreadBound t q)))))))).exists
  have hx0 : 0 < x := by linarith
  have hx8 : 0 < x ^ 8 := by positivity
  have hZ0 : 0 < 2 / x ^ 8 := by positivity
  have hZx : 2 / x ^ 8 * x ^ 8 ≤ 2 := by rw [div_mul_cancel₀ _ hx8.ne']
  obtain ⟨s₁, s₂, s₃, s₄, -, -, s₇⟩ :=
    sizes_of_large htq hZ0 hx1 hZx hk le_rfl f₁ f₂ f₃ f₄ f₆
  have hsz : sizeR t q (2 / x ^ 8) x ≤ 1 :=
    (sizeR_le hZ0 hx1 hZx).trans (by rw [div_le_one hx0]; exact f₅)
  exact (logConst_disc h₀ h₁ htq hn hk hZ0 hx0 s₁ s₂ s₃ (by linarith) s₇ hsz).1.analyticAt
    (ball_mem_nhds _ hZ0)

theorem mass₀_pos (htq : t < q) (hn : 2 * q ≤ n) : 0 < mass₀ t q n := by
  obtain ⟨κ, hκ, hgap⟩ := energy₀_gap (n := n) htq hn
  have hi : Integrable fun y : Blocks t n → ℝ => Real.exp (-(energy₀ q y / 2)) :=
    (square_integrable (show 0 < κ / 2 by positivity)).mono'
      (Real.continuous_exp.comp ((energy₀_continuous.div_const 2).neg)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        have := hgap y
        exact Real.exp_le_exp.mpr (by linarith))
  exact integral_exp_pos hi

/-- The Taylor coefficients of the exponential of the constant. -/
theorem exp_coefficients (h₀ : 0 < p) (h₁ : p < 1) (htq : t < q) (hn : 4 * q ≤ n) {M : ℕ}
    (hk : 8 * (M + 1) ≤ k) {i : ℕ} (hi : i ≤ M) :
    PowerSeries.coeff i (tay fun z => Complex.exp (logConst t q n k p z)) =
      moment₀ t q n p i / mass₀ t q n := by
  set m₀ := 2 * (M + 1) with hm₀
  have hW := mass₀_pos (n := n) htq (by omega)
  have hW0 : ((mass₀ t q n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have hC := logConst_analytic h₀ h₁ htq hn (show 1 ≤ k by omega)
  have hE : AnalyticAt ℂ (fun z => Complex.exp (logConst t q n k p z)) 0 := hC.cexp
  obtain ⟨K, hK, hasym⟩ := exp_asymptotic h₀ h₁ htq hn (Q := 8 * (M + 1)) (k := k) (m₀ := m₀)
    (by omega) hk (by omega)
  let P : ℂ → ℂ := fun z => ∑ m ∈ Finset.range m₀, moment₀ t q n p m / mass₀ t q n * z ^ m
  have hP : AnalyticAt ℂ P 0 := by
    have : ∀ m ∈ Finset.range m₀, AnalyticAt ℂ
      (fun z : ℂ => moment₀ t q n p m / mass₀ t q n * z ^ m) 0 := fun m _ => by fun_prop
    exact Finset.analyticAt_fun_sum _ this
  have hlim : Tendsto (fun x : ℝ => (((x ^ 8)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h₂ : Tendsto (fun x : ℝ => (x ^ 8)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop (by norm_num)).inv_tendsto_atTop
    have := (Complex.continuous_ofReal.tendsto 0).comp h₂
    rwa [Complex.ofReal_zero] at this
  have hd := tay_vanish (hE.fun_sub hP) (l := (atTop : Filter ℝ))
    (φ := fun x => (((x ^ 8)⁻¹ : ℝ) : ℂ)) hlim (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      have : (x ^ 8)⁻¹ ≠ 0 := by positivity
      exact_mod_cast this) (m := M) (K := K / mass₀ t q n) (by
      filter_upwards [hasym, eventually_gt_atTop 0] with x hx hx0
      rw [integral_model h₀.le h₁.le htq hn] at hx
      set z : ℂ := (((x ^ 8)⁻¹ : ℝ) : ℂ) with hz
      have hzn : ‖z‖ = (x ^ 8)⁻¹ := by
        rw [hz, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have e : Complex.exp (logConst t q n k p z) - P z =
          (Complex.exp (logConst t q n k p z) * mass₀ t q n -
            ∑ m ∈ Finset.range m₀, moment₀ t q n p m * z ^ m) / mass₀ t q n := by
        rw [sub_div, mul_div_cancel_right₀ _ hW0, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hW.le, hzn, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right (hx.trans (le_of_eq ?_)) hW.le
      rw [inv_pow, ← pow_mul])
  rw [tay_sub hE hP] at hd
  rw [coeff_eq_of_dvd hd hi, coeff_tay_poly, if_pos (by omega)]

theorem expCoeff_continuous (q n : ℕ) (p : ℝ) (i : ℕ) :
    Continuous fun ξ : EuclideanSpace ℝ (Blocks q n) => expCoeff q n p i ξ := by
  have h₁ : ∀ m, Continuous fun ξ : EuclideanSpace ℝ (Blocks q n) =>
      PowerSeries.coeff m (action q n p ξ) := by
    intro m
    simp only [action, PowerSeries.coeff_mk]
    split_ifs
    · exact continuous_const
    · fun_prop
  have h₂ : ∀ l m, Continuous fun ξ : EuclideanSpace ℝ (Blocks q n) =>
      PowerSeries.coeff m (action q n p ξ ^ l) := by
    intro l
    induction l with
    | zero => intro m; simp only [pow_zero]; exact continuous_const
    | succ l ih =>
      intro m
      simp only [pow_succ, PowerSeries.coeff_mul]
      exact continuous_finsetSum _ fun i _ => (ih i.1).mul (h₁ i.2)
  unfold expCoeff
  exact continuous_finsetSum _ fun l _ => (h₂ l i).div_const _

/-- The moments of the statement. -/
theorem moments_eq (htq : t < q) (hn : 4 * q ≤ n) (hl : 0 < lam) (hl' : lam < topIndex t q n)
    {z : ℝ} (hz0 : 0 < z) (hz : z ^ 2 * (variance t q n lam * topIndex t q n) = 1) (i : ℕ) :
    PowerSeries.coeff i (moments t q n lam) =
      (z : ℂ) ^ i * (moment₀ t q n (density t q n lam) i / mass₀ t q n) := by
  obtain ⟨h₀, h₁⟩ := density_range hl hl'
  set p := density t q n lam with hp
  have hv : 0 < p * (1 - p) := mul_pos h₀ (sub_pos.mpr h₁)
  have hd : (0 : ℝ) < topIndex t q n := by exact_mod_cast hl.trans hl'
  have hz' : z ^ 2 * (p * (1 - p) * topIndex t q n) = 1 := hz
  obtain ⟨K, hK, gap⟩ := gram_gap htq
  have hP : (gramMat t q n p).PosDef :=
    gram_posDef (div_pos (mul_pos hv hd) (by linarith)) (gap n (by omega) p hv.le)
  have hW := mass₀_pos (n := n) htq (by omega)
  have hW0 : ((mass₀ t q n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have hZ : 0 < mass t q n p := gauss_pos hP
  have hZ0 : ((mass t q n p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  -- the change of scale
  have hquad : ∀ y : Blocks t n → ℝ, quad (gramMat t q n p) (z • y) = energy₀ q y := by
    intro y
    have h₂ : ∀ B : Blocks q n, realSum (z • y) B = z * realSum y B := fun B => by
      rw [realSum, realSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    rw [quad_gram, energy₀]
    simp only [h₂, mul_pow, ← Finset.mul_sum]
    have h₃ : p * (1 - p) * z ^ 2 = (topIndex t q n : ℝ)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      linarith
    rw [← mul_assoc, h₃]
  have hsums : ∀ (y : Blocks t n → ℝ) (B : Blocks q n), (sums q (z • y)) B = z * realSum y B := by
    intro y B
    change realSum (z • y) B = _
    rw [realSum, realSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  set N := Module.finrank ℝ (Blocks t n → ℝ)
  have hc0 : (0 : ℝ) < |(z ^ N)⁻¹| := by positivity
  have hmass : mass₀ t q n = |(z ^ N)⁻¹| * mass t q n p := by
    have h₂ := Measure.integral_comp_smul (volume : Measure (Blocks t n → ℝ))
      (fun θ => Real.exp (-(quad (gramMat t q n p) θ) / 2)) z
    rw [smul_eq_mul] at h₂
    rw [mass, ← h₂, mass₀]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [hquad, neg_div]
  have hcont : Continuous fun ξ : EuclideanSpace ℝ (Blocks q n) => expCoeff q n p i ξ :=
    expCoeff_continuous q n p i
  have h₃ := Measure.integral_comp_smul (volume : Measure (Blocks t n → ℝ))
    (fun θ => ((Real.exp (-(quad (gramMat t q n p) θ) / 2) : ℝ) : ℂ) *
      expCoeff q n p i (sums q θ)) z
  have h₄ : ∫ y : Blocks t n → ℝ, ((Real.exp (-(quad (gramMat t q n p) (z • y)) / 2) : ℝ) : ℂ) *
      expCoeff q n p i (sums q (z • y)) = (z : ℂ) ^ i * moment₀ t q n p i := by
    rw [moment₀, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [hquad, expCoeff_eq h₀ h₁ hz' y _ (hsums y) i, form_up]
    have : ((Real.exp (-(energy₀ q y) / 2) : ℝ) : ℂ) =
        Complex.exp (-(1 / 2) * (energy₀ q y : ℂ)) := by
      push_cast; congr 1; ring
    rw [this]; ring
  rw [h₄, Complex.real_smul] at h₃
  rw [moments, PowerSeries.coeff_mk]
  change ∫ x, expCoeff q n p i x ∂(ProbabilityTheory.multivariateGaussian 0
    ((p * (1 - p))⁻¹ • projection t q n)) = _
  rw [integral_law hv hP hcont, mul_div_assoc', h₃, hmass]
  have hc : ((|(z ^ N)⁻¹| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  rw [Complex.ofReal_mul, mul_div_mul_left _ _ hc, inv_mul_eq_div]

/-- **The corrections.** -/
theorem coef_formal (htq : t < q) (hn : 4 * q ≤ n) (hl : 0 < lam) (hl' : lam < topIndex t q n)
    {z : ℝ} (hz0 : 0 < z) (hz : z ^ 2 * (variance t q n lam * topIndex t q n) = 1) {M : ℕ}
    (hk : 8 * (M + 1) ≤ k) {m : ℕ} (hm : m ≤ M) :
    coefC t q n k (density t q n lam) m * (z : ℂ) ^ m =
      ∑ l ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (l + 1) / l *
        PowerSeries.coeff m ((moments t q n lam - 1) ^ l) := by
  obtain ⟨h₀, h₁⟩ := density_range hl hl'
  set p := density t q n lam with hp
  have hC := logConst_analytic h₀ h₁ htq hn (show 1 ≤ k by omega)
  have hD : AnalyticAt ℂ (fun w => logConst t q n k p (w * z)) 0 :=
    hC.comp_of_eq (by fun_prop) (by simp)
  have hD0 : logConst t q n k p (0 * z) = 0 := by rw [zero_mul, logConst_zero h₀.le h₁.le]
  have hdvd : PowerSeries.X ^ (m + 1) ∣
      (tay fun w => Complex.exp (logConst t q n k p (w * z))) - moments t q n lam := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [map_sub, tay_scale (f := fun w => Complex.exp (logConst t q n k p w)) hC.cexp,
      PowerSeries.coeff_rescale, exp_coefficients h₀ h₁ htq hn hk (by omega : i ≤ M),
      moments_eq htq hn hl hl' hz0 hz, sub_self]
  have key := tay_log hD hD0 hdvd
  rw [tay_scale hC, PowerSeries.coeff_rescale, coeff_tay] at key
  rw [← key, coefC, mul_comm]

end

end DesignCount
