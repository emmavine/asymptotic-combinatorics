module

public import DesignCount.Polynomials

@[expose] public section

/-!
# The coefficients of the remainder are the cumulants

The Taylor coefficients of `cubic` are `i^r κ_r / r!` for `r ≥ 3`, where the cumulants `κ_r` are
defined by derivatives of a real function (`coeff_quot`). Hence the series `action` of the statement is
the Taylor series of the remainder after a change of scale (`action_eq`).
-/

namespace DesignCount

open Metric Set Filter Topology Finset

noncomputable section

/-- Derivatives along the real line. -/
theorem iteratedDeriv_real {f : ℂ → ℂ} {g : ℝ → ℝ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ u : ℝ in 𝓝 0, f u = g u) (r : ℕ) :
    iteratedDeriv r f 0 = (iteratedDeriv r g 0 : ℝ) := by
  have key : ∀ r, ∀ᶠ u : ℝ in 𝓝 0, iteratedDeriv r f u = (iteratedDeriv r g u : ℝ) := by
    intro r
    induction r with
    | zero => simpa using h
    | succ r ih =>
      have ha : ∀ᶠ u : ℝ in 𝓝 (0 : ℝ), AnalyticAt ℂ f u := by
        have hc : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝 0) (𝓝 0) :=
          Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
        exact hc.eventually hf.eventually_analyticAt
      filter_upwards [ih.eventually_nhds, ha] with u hu hau
      have hd : DifferentiableAt ℂ (iteratedDeriv r f) (u : ℂ) := by
        rw [iteratedDeriv_eq_iterate]; exact (AnalyticAt.iterated_deriv hau r).differentiableAt
      set e := deriv (iteratedDeriv r f) (u : ℂ) with he
      have h₁ : HasDerivAt (fun x : ℝ => (iteratedDeriv r f x).re) e.re u :=
        hd.hasDerivAt.real_of_complex
      have h₂ : HasDerivAt (iteratedDeriv r g) e.re u := by
        refine h₁.congr_of_eventuallyEq ?_
        filter_upwards [hu] with x hx
        rw [hx, Complex.ofReal_re]
      have h₃ : HasDerivAt (fun x : ℝ => iteratedDeriv r f x) e u := hd.hasDerivAt.comp_ofReal
      have h₄ : HasDerivAt (fun x : ℝ => iteratedDeriv r f x) (e.re : ℂ) u := by
        refine h₂.ofReal_comp.congr_of_eventuallyEq ?_
        filter_upwards [hu] with x hx using hx
      rw [iteratedDeriv_succ, iteratedDeriv_succ, h₂.deriv, ← h₃.unique h₄]
  have := (key r).self_of_nhds
  simpa using this

variable {p : ℝ}

/-- The logarithm of the moment generating function. -/
def logMean (p : ℝ) (w : ℂ) : ℂ := Complex.log (1 - p + p * Complex.exp w)

theorem logMean_analytic (p : ℝ) : AnalyticAt ℂ (logMean p) 0 := by
  have h : AnalyticAt ℂ (fun w : ℂ => 1 - (p : ℂ) + p * Complex.exp w) 0 := by fun_prop
  refine h.clog ?_
  simp

theorem logMean_zero (p : ℝ) : logMean p 0 = 0 := by simp [logMean]

theorem logMean_deriv (h₀ : 0 < p) (h₁ : p < 1) (r : ℕ) :
    iteratedDeriv r (logMean p) 0 = (kappa p r : ℂ) := by
  refine iteratedDeriv_real (logMean_analytic p) (Eventually.of_forall fun u => ?_) r
  have hp : 0 < 1 - p + p * Real.exp u := by
    have := mul_pos h₀ (Real.exp_pos u); linarith
  rw [logMean, Complex.ofReal_log hp.le]
  push_cast
  rfl

theorem phi_factor (p : ℝ) (u : ℂ) : phi p u =
    Complex.exp (-(p * Complex.I) * u) * (1 - p + p * Complex.exp (u * Complex.I)) := by
  have e₁ : Complex.exp (Complex.I * ((1 - p) * u)) =
      Complex.exp (-(p * Complex.I) * u) * Complex.exp (u * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e₂ : Complex.I * (-p * u) = -(p * Complex.I) * u := by ring
  rw [phi, e₁, e₂]; ring

/-- Two functions with the same exponential. -/
theorem eq_of_exp {f g : ℂ → ℂ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (hf₀ : f 0 = 0)
    (hg₀ : g 0 = 0) (h : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.exp (f z) = Complex.exp (g z)) :
    f =ᶠ[𝓝 0] g := by
  have small : ∀ {f : ℂ → ℂ}, ContinuousAt f 0 → f 0 = 0 → ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖ < 1 := by
    intro f hf hf₀
    have := hf.norm.tendsto
    rw [hf₀, norm_zero] at this
    exact this.eventually_lt_const one_pos
  filter_upwards [h, small hf hf₀, small hg hg₀] with z hz h₁ h₂
  have i₁ := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt h₁)
  have i₂ := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt h₂)
  have hπ := Real.pi_gt_three
  rw [← Complex.log_exp (x := f z) (by linarith) (by linarith), hz,
    Complex.log_exp (by linarith) (by linarith)]

/-- The cubic part in terms of the logarithm of the moment generating function. -/
theorem cubic_near (h₀ : 0 < p) (h₁ : p < 1) : cubic p =ᶠ[𝓝 0] fun u =>
    (logMean p (u * Complex.I) + -(p * Complex.I) * u) + p * (1 - p) / 2 * u ^ 2 := by
  have hc := cubic_differentiableOn h₀.le h₁.le
  have hb : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hL : AnalyticAt ℂ (fun u => logMean p (u * Complex.I)) 0 :=
    (logMean_analytic p).comp_of_eq (by fun_prop) (by simp)
  refine eq_of_exp (hc.differentiableAt hb).continuousAt ?_ (cubic_zero p) ?_ ?_
  · exact ((hL.add (by fun_prop)).add (by fun_prop)).continuousAt
  · simp [logMean_zero]
  · have hne : ∀ᶠ u in 𝓝 (0 : ℂ), 1 - (p : ℂ) + p * Complex.exp (u * Complex.I) ≠ 0 := by
      have hcont : ContinuousAt (fun u : ℂ => 1 - (p : ℂ) + p * Complex.exp (u * Complex.I)) 0 := by
        fun_prop
      refine hcont.eventually_ne ?_
      simp
    filter_upwards [hb, hne] with u hu hne
    have e₁ : Complex.exp (cubic p u) =
        phi p u * Complex.exp (p * (1 - p) * u ^ 2 / 2) := by
      rw [phase_exp h₀.le h₁.le hu, ← Complex.exp_add]; congr 1; ring
    rw [e₁, phi_factor, Complex.exp_add, Complex.exp_add, logMean, Complex.exp_log hne]
    have e₂ : (p : ℂ) * (1 - p) / 2 * u ^ 2 = p * (1 - p) * u ^ 2 / 2 := by ring
    rw [e₂]; ring

/-- **The coefficients of `quot` are the cumulants.** -/
theorem coeff_quot (h₀ : 0 < p) (h₁ : p < 1) {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff m (tay (quot p)) =
      Complex.I ^ (m + 2) * kappa p (m + 2) / (m + 2).factorial := by
  have hL : AnalyticAt ℂ (fun u => logMean p (u * Complex.I)) 0 :=
    (logMean_analytic p).comp_of_eq (by fun_prop) (by simp)
  have e₁ : PowerSeries.coeff m (tay (quot p)) = PowerSeries.coeff (m + 2) (tay (cubic p)) := by
    have : cubic p = fun u => u ^ 2 * quot p u := funext fun u => (quot_mul h₀.le h₁.le u).symm
    rw [this, tay_mul (f := fun u => u ^ 2) (by fun_prop) (quot_analytic h₀.le h₁.le),
      tay_pow (f := fun z => z) (by fun_prop), tay_id, mul_comm, PowerSeries.coeff_mul_X_pow]
  have hmono : ∀ (c : ℂ) (j : ℕ), j < m + 2 →
      PowerSeries.coeff (m + 2) (tay fun u : ℂ => c * u ^ j) = 0 := by
    intro c j hj
    rw [tay_mul (f := fun _ => c) (g := fun u => u ^ j) analyticAt_const (by fun_prop), tay_const,
      tay_pow (f := fun z => z) (by fun_prop), tay_id, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]
  have hlin : PowerSeries.coeff (m + 2) (tay fun u : ℂ => -(p * Complex.I) * u) = 0 := by
    have := hmono (-(p * Complex.I)) 1 (by omega)
    simpa only [pow_one] using this
  rw [e₁, tay_congr (cubic_near h₀ h₁),
    tay_add (f := fun u => logMean p (u * Complex.I) + -(p * Complex.I) * u)
      (g := fun u => p * (1 - p) / 2 * u ^ 2) (hL.add (by fun_prop)) (by fun_prop),
    map_add, hmono _ 2 (by omega), add_zero,
    tay_add (f := fun u => logMean p (u * Complex.I)) (g := fun u => -(p * Complex.I) * u) hL
      (by fun_prop), map_add, hlin, add_zero, tay_scale (logMean_analytic p),
    PowerSeries.coeff_rescale, coeff_tay, logMean_deriv h₀ h₁]
  ring

variable {t q n : ℕ}

/-- **The series of the statement.** -/
theorem action_eq (h₀ : 0 < p) (h₁ : p < 1) {z : ℝ}
    (hz : z ^ 2 * (p * (1 - p) * topIndex t q n) = 1) (y : Blocks t n → ℝ)
    (ξ : EuclideanSpace ℝ (Blocks q n)) (hξ : ∀ B, ξ B = z * realSum y B) :
    action q n p ξ = PowerSeries.rescale (z : ℂ) (tay (profile t q n p (up y))) := by
  ext m
  rw [PowerSeries.coeff_rescale, action, PowerSeries.coeff_mk]
  split_ifs with hm
  · subst hm
    rw [coeff_tay, iteratedDeriv_zero, profile_zero h₀.le h₁.le]; simp
  · rw [coeff_profile h₀.le h₁.le, coeff_quot h₀ h₁ (by omega)]
    have hinv : ((p * (1 - p) * topIndex t q n : ℝ) : ℂ)⁻¹ = (z : ℂ) ^ 2 := by
      have h₂ : (p * (1 - p) * topIndex t q n)⁻¹ = z ^ 2 := by
        rw [inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_right hz
      rw [← Complex.ofReal_inv, h₂]; push_cast; rfl
    have hs : ∑ B : Blocks q n, (ξ B : ℂ) ^ (m + 2) =
        (z : ℂ) ^ (m + 2) * ∑ B : Blocks q n, lineSum (up y) B ^ (m + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      have : lineSum (up y) B = (realSum y B : ℂ) := realSum_coe y B
      rw [hξ, this]; push_cast; ring
    rw [hinv, hs]
    ring

/-- The coefficients of the formal exponential. -/
theorem expCoeff_eq (h₀ : 0 < p) (h₁ : p < 1) {z : ℝ}
    (hz : z ^ 2 * (p * (1 - p) * topIndex t q n) = 1) (y : Blocks t n → ℝ)
    (ξ : EuclideanSpace ℝ (Blocks q n)) (hξ : ∀ B, ξ B = z * realSum y B) (m : ℕ) :
    expCoeff q n p m ξ = (z : ℂ) ^ m * term t q n p m (up y) := by
  rw [expCoeff, term_eq h₀.le h₁.le, action_eq h₀ h₁ hz y ξ hξ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow, PowerSeries.coeff_rescale]; ring

end

end DesignCount
