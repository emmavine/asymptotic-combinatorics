module

public import MultiIndex.Statement

/-!
# Exponential variables: Laplace transform, products, exponential bounds
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace MultiIndex

/-- Integration against the exponential law of mean one. -/
lemma lintegral_exp (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ t, f t ∂expMeasure 1 = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t)) * f t := by
  have hm : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  unfold expMeasure gammaMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hf,
    ← lintegral_add_compl (gammaPDF 1 1 * f) (measurableSet_Ioi (a := (0:ℝ)))]
  have h1 : ∫⁻ t in (Set.Ioi (0:ℝ))ᶜ, (gammaPDF 1 1 * f) t = 0 := by
    rw [Set.compl_Ioi, setLIntegral_congr Iio_ae_eq_Iic.symm]
    refine setLIntegral_eq_zero measurableSet_Iio fun t ht => ?_
    simp [gammaPDF_of_neg ht]
  rw [h1, add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [Pi.mul_apply]
  congr 1
  rw [gammaPDF_of_nonneg (le_of_lt ht)]
  simp

lemma exp_ae_pos : ∀ᵐ y ∂expMeasure 1, 0 < y := by
  rw [ae_iff]
  have hS : MeasurableSet {a : ℝ | ¬ 0 < a} :=
    (measurableSet_Ioi (a := (0:ℝ))).compl
  rw [← lintegral_indicator_one hS, lintegral_exp _ (measurable_one.indicator hS)]
  refine setLIntegral_eq_zero measurableSet_Ioi fun t (ht : 0 < t) => ?_
  simp [ht]

lemma exp_ae_nonneg : ∀ᵐ y ∂expMeasure 1, 0 ≤ y := exp_ae_pos.mono fun _ h => h.le

variable {E : Type*} [Fintype E]

/-- Independent exponential variables of mean one. -/
noncomputable abbrev expPi (E : Type*) [Fintype E] : Measure (E → ℝ) :=
  Measure.pi fun _ => expMeasure 1

lemma pi_ae_pos : ∀ᵐ w ∂expPi E, ∀ e, 0 < w e :=
  ae_all_iff.2 fun e =>
    (measurePreserving_eval (fun _ : E => expMeasure 1) e).quasiMeasurePreserving.ae exp_ae_pos

lemma integrable_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => Real.exp (-(t * x))) (expMeasure 1) := by
  refine Integrable.of_bound (C := 1) (by fun_prop) ?_
  filter_upwards [exp_ae_nonneg] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have := mul_nonneg ht hx
  linarith

/-- The Laplace transform. -/
lemma integral_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (-(t * x)) ∂expMeasure 1 = 1 / (1 + t) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (by fun_prop), lintegral_exp _ (by fun_prop)]
  have h : ∀ x : ℝ, ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (Real.exp (-(t * x)))
      = ENNReal.ofReal (Real.exp (-(1 + t) * x)) := fun x => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp_rw [h]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (by fun_prop), integral_exp_mul_Ioi (by linarith)]
  simp only [mul_zero, Real.exp_zero]
  rw [neg_div_neg_eq]

/-- A first-moment bound for an event dominated by a product of functions of the variables. -/
lemma prob_le_prod {A : Set (E → ℝ)} {f : E → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ e, Integrable (f e) (expMeasure 1)) (hf0 : ∀ e x, 0 ≤ f e x)
    (hA : ∀ w : E → ℝ, (∀ e, 0 < w e) → w ∈ A → 1 ≤ C * ∏ e, f e (w e)) :
    (expPi E).real A ≤ C * ∏ e, ∫ x, f e x ∂expMeasure 1 := by
  have hint : Integrable (fun w : E → ℝ => C * ∏ e, f e (w e)) (expPi E) :=
    (Integrable.fintype_prod hf).const_mul C
  have h0 : ∀ w : E → ℝ, 0 ≤ C * ∏ e, f e (w e) := fun w =>
    mul_nonneg hC (prod_nonneg fun e _ => hf0 e _)
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) hint 1
  rw [one_mul, integral_const_mul, integral_fintype_prod_eq_prod] at h1
  refine le_trans ?_ h1
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [pi_ae_pos] with w hw hA'
  exact hA w hw hA'

/-! ## Taylor bounds for the exponential -/

lemma exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have h1 : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
    have := Real.sum_le_exp_of_nonneg hx 5
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at this
    norm_num at this; linarith
  have h2 : 1 ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)
      * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) := by
    have : (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)
      * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) = 1 + x ^ 6 / 72 + x ^ 8 / 576 := by ring
    rw [this]; have := pow_nonneg hx 6; have := pow_nonneg hx 8; linarith
  have h3 : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by positivity
  have h4 : 0 < 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos h3.le (not_lt.1 h)
    linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h4]
  refine le_trans ?_ h1
  rw [inv_le_iff_one_le_mul₀ h4]; exact h2

lemma le_exp_neg {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have h := Real.exp_bound (x := -x) (by rwa [abs_neg, abs_of_nonneg hx]) (n := 5) (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h
  norm_num at h
  rw [abs_of_nonneg hx] at h
  have h2 := (abs_le.1 h).1
  have h3 : x ^ 5 ≤ x ^ 4 := pow_le_pow_of_le_one hx hx1 (by norm_num)
  have h4 := pow_nonneg hx 4
  nlinarith

end MultiIndex
