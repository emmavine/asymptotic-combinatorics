module

public import DesignCount.Series
public import DesignCount.Analytic

@[expose] public section

/-!
# The coefficients of the exponential of the remainder

For a fixed point `u` the function `z ↦ exp (R z u)` has Taylor coefficients `E_m(u)` which are
polynomials in `u`: they are entire and grow at most like a power of the norm (`term_differentiable`,
`term_growth`). On the ball of radius `x/2` their sum up to order `m₀` approximates the
exponential at `z = x^(-8)` up to a constant times `x^(-5 m₀)` (`term_approx`).
-/

namespace DesignCount

open Metric Set Filter Topology Finset

noncomputable section

variable {t q n : ℕ} {p : ℝ}

/-- The function of the scale attached to a point. -/
def profile (t q n : ℕ) (p : ℝ) (u : Blocks t n → ℂ) (z : ℂ) : ℂ := remainder t q n p z u

/-- The coefficients of the exponential. -/
def term (t q n : ℕ) (p : ℝ) (m : ℕ) (u : Blocks t n → ℂ) : ℂ :=
  PowerSeries.coeff m (tay fun z => Complex.exp (profile t q n p u z))

theorem quot_analytic (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : AnalyticAt ℂ (quot p) 0 :=
  (quot_differentiableOn h₀ h₁).analyticAt (ball_mem_nhds _ one_pos)

theorem profile_zero (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (u : Blocks t n → ℂ) : profile t q n p u 0 = 0 := by
  simp [profile, remainder, quot_zero h₀ h₁]

theorem quot_scaled_analytic (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (c : ℂ) :
    AnalyticAt ℂ (fun z => quot p (z * c)) 0 := by
  have h := quot_analytic h₀ h₁
  have h₂ : AnalyticAt ℂ (fun z : ℂ => z * c) 0 := by fun_prop
  exact h.comp_of_eq h₂ (by simp)

theorem profile_analytic (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (u : Blocks t n → ℂ) :
    AnalyticAt ℂ (profile t q n p u) 0 := by
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun B _ => ?_)
  exact analyticAt_const.mul (quot_scaled_analytic h₀ h₁ _)

/-- Taylor coefficients after a change of scale. -/
theorem tay_scale {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    tay (fun z => f (z * c)) = PowerSeries.rescale c (tay f) := by
  ext m
  rw [PowerSeries.coeff_rescale, coeff_tay, coeff_tay]
  have h : iteratedDeriv m (fun z => f (z * c)) 0 = c ^ m * iteratedDeriv m f 0 := by
    have hev : ∀ k, (fun z => iteratedDeriv k (fun z => f (z * c)) z) =ᶠ[𝓝 0]
        fun z => c ^ k * iteratedDeriv k f (z * c) := by
      intro k
      induction k with
      | zero => exact Eventually.of_forall fun z => by simp
      | succ k ih =>
        have h₁ : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ f (z * c) := by
          have hc : Tendsto (fun z : ℂ => z * c) (𝓝 0) (𝓝 0) := by
            have : Continuous fun z : ℂ => z * c := by fun_prop
            simpa using this.tendsto 0
          exact hc.eventually hf.eventually_analyticAt
        filter_upwards [ih.eventually_nhds, h₁] with z hz hz₁
        rw [iteratedDeriv_succ, EventuallyEq.deriv_eq hz]
        have h₂ : DifferentiableAt ℂ (iteratedDeriv k f) (z * c) :=
          by rw [iteratedDeriv_eq_iterate]; exact (AnalyticAt.iterated_deriv hz₁ k).differentiableAt
        have h₃ : HasDerivAt (fun z : ℂ => z * c) c z := by
          simpa using (hasDerivAt_id z).mul_const c
        have h₄ := (h₂.hasDerivAt.comp z h₃).const_mul (c ^ k)
        refine h₄.deriv.trans ?_
        rw [iteratedDeriv_succ, pow_succ]; ring
    have := (hev m).eq_of_nhds
    simpa using this
  rw [h]; ring

/-- The Taylor coefficients of the profile are power sums. -/
theorem coeff_profile (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (u : Blocks t n → ℂ) (m : ℕ) :
    PowerSeries.coeff m (tay (profile t q n p u)) =
      ((p * (1 - p) * topIndex t q n : ℝ) : ℂ)⁻¹ * (PowerSeries.coeff m (tay (quot p)) *
        ∑ B : Blocks q n, lineSum u B ^ (m + 2)) := by
  have ha : ∀ B ∈ (Finset.univ : Finset (Blocks q n)), AnalyticAt ℂ
      (fun z => lineSum u B ^ 2 * quot p (z * lineSum u B)) 0 := fun B _ =>
    analyticAt_const.mul (quot_scaled_analytic h₀ h₁ _)
  have e : profile t q n p u = fun z => ((p * (1 - p) * topIndex t q n : ℝ) : ℂ)⁻¹ *
      ∑ B : Blocks q n, lineSum u B ^ 2 * quot p (z * lineSum u B) := rfl
  rw [e, tay_mul (f := fun _ => ((p * (1 - p) * topIndex t q n : ℝ) : ℂ)⁻¹) analyticAt_const
    (Finset.analyticAt_fun_sum _ ha), tay_const, PowerSeries.coeff_C_mul,
    tay_sum (Finset.univ : Finset (Blocks q n)) ha, map_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [tay_mul (f := fun _ => lineSum u B ^ 2) analyticAt_const (quot_scaled_analytic h₀ h₁ _),
    tay_const, PowerSeries.coeff_C_mul, tay_scale (quot_analytic h₀ h₁), PowerSeries.coeff_rescale]
  ring

/-! ## Regularity and growth -/

/-- At most a power of the norm. -/
def Growth {E : Type*} [Norm E] (f : E → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ u, ‖f u‖ ≤ C * (1 + ‖u‖) ^ D

section Growth

variable {E : Type*} [NormedAddCommGroup E] {f g : E → ℂ}

theorem Growth.mul (hf : Growth f) (hg : Growth g) : Growth fun u => f u * g u := by
  obtain ⟨C, hC, D, h⟩ := hf
  obtain ⟨C', hC', D', h'⟩ := hg
  refine ⟨C * C', by positivity, D + D', fun u => ?_⟩
  rw [norm_mul, pow_add]
  calc _ ≤ (C * (1 + ‖u‖) ^ D) * (C' * (1 + ‖u‖) ^ D') :=
        mul_le_mul (h u) (h' u) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem Growth.const (c : ℂ) : Growth fun _ : E => c := ⟨‖c‖, norm_nonneg _, 0, fun u => by simp⟩

theorem Growth.add (hf : Growth f) (hg : Growth g) : Growth fun u => f u + g u := by
  obtain ⟨C, hC, D, h⟩ := hf
  obtain ⟨C', hC', D', h'⟩ := hg
  refine ⟨C + C', by positivity, D + D', fun u => ?_⟩
  have h1 : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg u)
  have e₁ : (1 + ‖u‖) ^ D ≤ (1 + ‖u‖) ^ (D + D') := pow_le_pow_right₀ h1 (by omega)
  have e₂ : (1 + ‖u‖) ^ D' ≤ (1 + ‖u‖) ^ (D + D') := pow_le_pow_right₀ h1 (by omega)
  calc _ ≤ ‖f u‖ + ‖g u‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖u‖) ^ (D + D') + C' * (1 + ‖u‖) ^ (D + D') :=
        add_le_add ((h u).trans (by gcongr)) ((h' u).trans (by gcongr))
    _ = _ := by ring

theorem Growth.sum {ι : Type*} (s : Finset ι) {F : ι → E → ℂ} (h : ∀ i ∈ s, Growth (F i)) :
    Growth fun u => ∑ i ∈ s, F i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Growth.const (E := E) 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Growth.pow (hf : Growth f) (k : ℕ) : Growth fun u => f u ^ k := by
  induction k with
  | zero => simpa using Growth.const (E := E) 1
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

end Growth

theorem lineSum_growth (B : Blocks q n) : Growth fun u : Blocks t n → ℂ => lineSum u B :=
  ⟨q.choose t, Nat.cast_nonneg _, 1, fun u => (lineSum_norm u B).trans (by
    rw [pow_one]; gcongr; linarith)⟩

theorem lineSum_differentiable (B : Blocks q n) :
    Differentiable ℂ fun u : Blocks t n → ℂ => lineSum u B := by
  simp only [← line_apply]; exact (line (t := t) B).differentiable

/-- The coefficients of the powers of a series which depends on a parameter. -/
theorem coeff_pow_regular {S : (Blocks t n → ℂ) → PowerSeries ℂ}
    (hd : ∀ m, Differentiable ℂ fun u => PowerSeries.coeff m (S u))
    (hg : ∀ m, Growth fun u => PowerSeries.coeff m (S u)) (k : ℕ) :
    ∀ m, Differentiable ℂ (fun u => PowerSeries.coeff m (S u ^ k)) ∧
      Growth fun u => PowerSeries.coeff m (S u ^ k) := by
  induction k with
  | zero =>
    intro m
    simp only [pow_zero]
    exact ⟨differentiable_const _, Growth.const _⟩
  | succ k ih =>
    intro m
    simp only [pow_succ, PowerSeries.coeff_mul]
    exact ⟨Differentiable.fun_sum fun i _ => (ih i.1).1.mul (hd i.2),
      Growth.sum _ fun i _ => (ih i.1).2.mul (hg i.2)⟩

theorem term_eq (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (m : ℕ) (u : Blocks t n → ℂ) :
    term t q n p m u = ∑ k ∈ range (m + 1),
      PowerSeries.coeff m (tay (profile t q n p u) ^ k) / k.factorial :=
  tay_exp (profile_analytic h₀ h₁ u) (profile_zero h₀ h₁ u) m

theorem term_regular (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (m : ℕ) :
    Differentiable ℂ (term t q n p m) ∧ Growth (term t q n p m) := by
  have h := coeff_pow_regular (S := fun u : Blocks t n → ℂ => tay (profile t q n p u))
    (fun m => by
      simp only [coeff_profile h₀ h₁]
      refine (Differentiable.const_mul ?_ _)
      refine (Differentiable.const_mul ?_ _)
      exact Differentiable.fun_sum fun B _ => (lineSum_differentiable B).pow _)
    (fun m => by
      simp only [coeff_profile h₀ h₁]
      exact (Growth.const _).mul ((Growth.const _).mul
        (Growth.sum _ fun B _ => (lineSum_growth B).pow _)))
  have e : term t q n p m = fun u => ∑ k ∈ range (m + 1),
      PowerSeries.coeff m (tay (profile t q n p u) ^ k) * ((k.factorial : ℂ)⁻¹) := by
    funext u; rw [term_eq h₀ h₁]; exact sum_congr rfl fun k _ => div_eq_mul_inv _ _
  rw [e]
  exact ⟨Differentiable.fun_sum fun k _ => (h k m).1.mul_const _,
    Growth.sum _ fun k _ => (h k m).2.mul (Growth.const _)⟩

/-! ## Approximation -/

theorem quot_norm (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) : ‖quot p w‖ ≤ ‖w‖ := by
  by_cases h : w = 0
  · rw [h, quot_zero h₀ h₁]
  · have hp : 0 < ‖w‖ := norm_pos_iff.mpr h
    have h₂ := cubic_norm h₀ h₁ (mem_ball_zero_iff.mpr hw)
    rw [← quot_mul h₀ h₁, norm_mul, norm_pow] at h₂
    have h₃ := var_le p
    refine le_of_mul_le_mul_left (h₂.trans ?_) (pow_pos hp 2)
    calc 2 * (p * (1 - p)) * ‖w‖ ^ 3 ≤ 1 * ‖w‖ ^ 3 := by gcongr; linarith
      _ = _ := by ring

/-- The size of the profile. -/
theorem profile_norm (h₀ : 0 < p) (h₁ : p < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ u : Blocks t n → ℂ, ‖u‖ ≤ x →
      ∀ z : ℂ, C * x ^ 3 * ‖z‖ ≤ 1 →
        DifferentiableAt ℂ (profile t q n p u) z ∧ ‖profile t q n p u z‖ ≤ C * x ^ 3 * ‖z‖ := by
  set b : ℝ := (q.choose t : ℝ) with hb
  set A : ℝ := |(p * (1 - p) * topIndex t q n)⁻¹| * (Fintype.card (Blocks q n) * b ^ 3) with hA
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A + b + 1, by linarith, fun x hx u hu z hz => ?_⟩
  have hx3 : x ≤ x ^ 3 := by nlinarith [sq_nonneg x, mul_nonneg (by linarith : 0 ≤ x) (by nlinarith : 0 ≤ x ^ 2 - 1)]
  have hline : ∀ B : Blocks q n, ‖lineSum u B‖ ≤ b * x := fun B =>
    (lineSum_norm u B).trans (by gcongr)
  have hsmall : ∀ B : Blocks q n, ‖z * lineSum u B‖ < 1 := by
    intro B
    rcases (norm_nonneg z).eq_or_lt with h | h
    · rw [norm_mul, ← h, zero_mul]; exact one_pos
    · have hx0 : 0 < x ^ 3 := by positivity
      calc ‖z * lineSum u B‖ ≤ ‖z‖ * (b * x) := by rw [norm_mul]; gcongr; exact hline B
        _ ≤ ‖z‖ * (b * x ^ 3) := by gcongr
        _ < ‖z‖ * ((A + b + 1) * x ^ 3) := by gcongr; linarith
        _ ≤ 1 := by linarith
  constructor
  · refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun B _ => ?_) _
    refine DifferentiableAt.const_mul ?_ _
    have h₂ := (quot_differentiableOn h₀.le h₁.le).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hsmall B)))
    exact h₂.comp z (by fun_prop)
  · have h₂ : ‖∑ B : Blocks q n, lineSum u B ^ 2 * quot p (z * lineSum u B)‖ ≤
        Fintype.card (Blocks q n) * (b ^ 3 * x ^ 3 * ‖z‖) := by
      refine (norm_sum_le _ _).trans ?_
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
      refine sum_le_sum fun B _ => ?_
      rw [norm_mul, norm_pow]
      calc ‖lineSum u B‖ ^ 2 * ‖quot p (z * lineSum u B)‖ ≤ (b * x) ^ 2 * (‖z‖ * (b * x)) := by
            have h₃ := quot_norm h₀.le h₁.le (hsmall B)
            rw [norm_mul] at h₃
            have h₄ := hline B
            gcongr
            exact h₃.trans (by gcongr)
        _ = _ := by ring
    change ‖((p * (1 - p) * topIndex t q n : ℝ) : ℂ)⁻¹ * _‖ ≤ _
    rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
    have hz0 : 0 ≤ x ^ 3 * ‖z‖ := by positivity
    calc _ ≤ |(p * (1 - p) * topIndex t q n)⁻¹| *
          (Fintype.card (Blocks q n) * (b ^ 3 * x ^ 3 * ‖z‖)) := by gcongr
      _ = A * (x ^ 3 * ‖z‖) := by rw [hA]; ring
      _ ≤ (A + b + 1) * (x ^ 3 * ‖z‖) := by gcongr; linarith
      _ = _ := by ring

/-- **The partial sums approximate the exponential.** -/
theorem term_approx (h₀ : 0 < p) (h₁ : p < 1) {m₀ : ℕ} (hm : 1 ≤ m₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ u : Blocks t n → ℂ, ‖u‖ ≤ x →
      ‖remainder t q n p ((x ^ 8)⁻¹ : ℝ) u‖ ≤ 1 ∧
      ‖(∑ m ∈ range m₀, term t q n p m u * (((x ^ 8)⁻¹ : ℝ) : ℂ) ^ m) -
        Complex.exp (remainder t q n p ((x ^ 8)⁻¹ : ℝ) u)‖ ≤ C * (x ^ 5)⁻¹ ^ m₀ := by
  obtain ⟨A, hA, H⟩ := profile_norm (t := t) (q := q) (n := n) h₀ h₁
  refine ⟨12 * (2 * A) ^ m₀, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (4 * A)] with x hx1 hxA
  intro u hu
  have hx0 : 0 < x := by linarith
  have hx3 : 0 < x ^ 3 := by positivity
  set z : ℂ := (((x ^ 8)⁻¹ : ℝ) : ℂ) with hz
  have hzn : ‖z‖ = (x ^ 8)⁻¹ := by
    rw [hz, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set R := (A * x ^ 3)⁻¹ with hR
  have hR0 : 0 < R := by positivity
  have hdisc : ∀ w ∈ ball (0 : ℂ) R, A * x ^ 3 * ‖w‖ ≤ 1 := by
    intro w hw
    have := (mem_ball_zero_iff.mp hw).le
    calc A * x ^ 3 * ‖w‖ ≤ A * x ^ 3 * R := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hAz : A * x ^ 3 * ‖z‖ = A / x ^ 5 := by rw [hzn]; field_simp
  have hx5 : x ≤ x ^ 5 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 5 := pow_le_pow_right₀ hx1 (by norm_num)
  have hz4 : ‖z‖ ≤ R / 4 := by
    rw [hR, div_eq_mul_inv, ← mul_inv, hzn]
    refine inv_anti₀ (by positivity) ?_
    calc A * x ^ 3 * 4 = 4 * A * x ^ 3 := by ring
      _ ≤ x ^ 5 * x ^ 3 := by gcongr; linarith
      _ = _ := by ring
  let F : ℂ → ℂ := fun w => Complex.exp (profile t q n p u w) - 1
  have hF0 : F 0 = 0 := by simp [F, profile_zero h₀.le h₁.le]
  have hFd : DifferentiableOn ℂ F (ball 0 R) := fun w hw =>
    (((H x hx1 u hu w (hdisc w hw)).1.cexp).sub_const 1).differentiableWithinAt
  have hpr : ∀ w ∈ ball (0 : ℂ) R, ‖profile t q n p u w‖ ≤ 1 := fun w hw =>
    (H x hx1 u hu w (hdisc w hw)).2.trans (hdisc w hw)
  have hFre : ∀ w ∈ ball (0 : ℂ) R, (F w).re ≤ 3 := by
    intro w hw
    have h₂ : ‖Complex.exp (profile t q n p u w)‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hpr w hw))
    have h₃ := (Complex.re_le_norm (Complex.exp (profile t q n p u w))).trans h₂
    simp only [F, Complex.sub_re, Complex.one_re]
    linarith [Real.exp_one_lt_d9]
  have key := taylor_bound hR0 (by norm_num : (0 : ℝ) < 3) hFd hF0 hFre m₀ hz4
  have hzball : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  refine ⟨hpr z hzball, ?_⟩
  have hcoef : ∀ j, (j.factorial : ℂ)⁻¹ * iteratedDeriv j F 0 =
      term t q n p j u - if j = 0 then 1 else 0 := by
    intro j
    rw [← coeff_tay]
    have h₂ := tay_sub (f := fun z => Complex.exp (profile t q n p u z)) (g := fun _ => 1)
      (profile_analytic h₀.le h₁.le u).cexp analyticAt_const
    change PowerSeries.coeff j (tay fun z => Complex.exp (profile t q n p u z) - 1) = _
    rw [h₂, tay_const, map_sub, PowerSeries.coeff_C]
    rfl
  have hsum : ∑ j ∈ range m₀, (j.factorial : ℂ)⁻¹ * iteratedDeriv j F 0 * z ^ j =
      (∑ m ∈ range m₀, term t q n p m u * z ^ m) - 1 := by
    simp only [hcoef, sub_mul, sum_sub_distrib]
    congr 1
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
    rw [if_pos (by omega), pow_zero]
  rw [hsum] at key
  have e : F z - ((∑ m ∈ range m₀, term t q n p m u * z ^ m) - 1) =
      -((∑ m ∈ range m₀, term t q n p m u * z ^ m) - Complex.exp (remainder t q n p z u)) := by
    simp only [F, profile]; ring
  rw [e, norm_neg] at key
  refine key.trans (le_of_eq ?_)
  have h₄ : 2 * ‖z‖ / R = 2 * A * (x ^ 5)⁻¹ := by rw [hR, hzn]; field_simp
  rw [h₄, mul_pow]; ring

end

end DesignCount
