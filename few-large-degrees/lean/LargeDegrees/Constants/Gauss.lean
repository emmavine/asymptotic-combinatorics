module

public import Mathlib

@[expose] public section

/-!
# Gaussian moments

The expectation under the density proportional to `exp (-xᵀ Q x)`, its reduction to independent standard normal
variables, and the two moments of Wick's formula that are needed.
-/

namespace LargeDegrees.Constants

open MeasureTheory ProbabilityTheory Matrix Finset WithLp Set
open scoped Real RealInnerProductSpace NNReal ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expectation of `φ` when `ξ` has density proportional to `exp (-xᵀ Q x)`. -/
def Gexp (Q : Matrix ι ι ℝ) (φ : (ι → ℝ) → ℝ) : ℝ :=
  (∫ x, φ x * Real.exp (-(x ⬝ᵥ Q *ᵥ x))) / ∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ Q *ᵥ x))

/-- Independent standard normal variables. -/
def std (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (std ι) := by unfold std; infer_instance

lemma std_eq_withDensity :
    std ι = volume.withDensity fun x : ι → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hint : Integrable (fun x : ι → ℝ => ∏ i, gaussianPDFReal 0 1 (x i))
      (Measure.pi fun i => volume.restrict (s i)) :=
    Integrable.fintype_prod fun i => (integrable_gaussianPDFReal 0 1).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod (f := fun _ => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _]
  exact prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

lemma integral_std (φ : (ι → ℝ) → ℝ) :
    ∫ x, φ x ∂std ι = (√(2 * π))⁻¹ ^ Fintype.card ι * ∫ x, φ x * Real.exp (-(x ⬝ᵥ x) / 2) := by
  rw [std_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (by exact (Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : ∏ i, gaussianPDFReal 0 1 (x i) = (√(2 * π))⁻¹ ^ Fintype.card ι * Real.exp (-(x ⬝ᵥ x) / 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum]
    congr 2
    rw [dotProduct, ← sum_neg_distrib, sum_div]
    exact sum_congr rfl fun i _ => by ring
  dsimp only
  rw [ENNReal.toReal_ofReal (prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _), h, smul_eq_mul]
  ring

/-- Change of variables `x = T g`. -/
lemma Gexp_eq_std {Q T : Matrix ι ι ℝ} (hT : Tᵀ * ((2 : ℝ) • Q) * T = 1) (φ : (ι → ℝ) → ℝ) (hφ : Continuous φ) :
    Gexp Q φ = ∫ g, φ (T *ᵥ g) ∂std ι := by
  have hdet : T.det ≠ 0 := fun h => by
    have := congrArg det hT
    rw [det_mul, det_mul, h, det_one, mul_zero] at this
    exact zero_ne_one this
  have hq : ∀ g : ι → ℝ, (T *ᵥ g) ⬝ᵥ Q *ᵥ (T *ᵥ g) = (g ⬝ᵥ g) / 2 := by
    intro g
    have h : (T *ᵥ g) ⬝ᵥ ((2 : ℝ) • Q) *ᵥ (T *ᵥ g) = g ⬝ᵥ (Tᵀ * ((2 : ℝ) • Q) * T) *ᵥ g := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec g Tᵀ, vecMul_transpose]
    rw [hT, one_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul] at h
    linarith
  have cv : ∀ f : (ι → ℝ) → ℝ, Continuous f → ∫ g, f (T *ᵥ g) = |T.det|⁻¹ * ∫ x, f x := by
    intro f hf
    have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
    have h := integral_map (μ := (volume : Measure (ι → ℝ))) (φ := toLin' T)
      (LinearMap.continuous_of_finiteDimensional (toLin' T)).measurable.aemeasurable
      (f := f) hf.aestronglyMeasurable
    rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul] at h
    simpa only [toLin'_apply] using h.symm
  have cq : Continuous fun x : ι → ℝ => Real.exp (-(x ⬝ᵥ Q *ᵥ x)) := by
    refine Real.continuous_exp.comp (Continuous.neg ?_)
    exact continuous_id.dotProduct (LinearMap.continuous_of_finiteDimensional (toLin' Q))
  have num := cv (fun x => φ x * Real.exp (-(x ⬝ᵥ Q *ᵥ x))) (hφ.mul cq)
  have den := cv (fun x => Real.exp (-(x ⬝ᵥ Q *ᵥ x))) cq
  simp only [hq, ← neg_div] at num den
  have one := integral_std (ι := ι) fun _ => 1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at one
  have c0 : (√(2 * π))⁻¹ ^ Fintype.card ι ≠ 0 := by
    have : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    positivity
  have hd0 : |T.det|⁻¹ ≠ 0 := inv_ne_zero (abs_ne_zero.2 hdet)
  rw [integral_std, num, den] at *
  unfold Gexp
  set A := ∫ x, φ x * Real.exp (-(x ⬝ᵥ Q *ᵥ x))
  set B := ∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ Q *ᵥ x))
  have B0 : B ≠ 0 := fun h => by
    rw [h, mul_zero, mul_zero] at one
    exact one_ne_zero one
  rw [div_eq_iff B0]
  linear_combination A * one

/-- The law of a linear form of independent standard normal variables. -/
lemma map_std_dot (a : ι → ℝ) : (std ι).map (fun g => a ⬝ᵥ g) = gaussianReal 0 (a ⬝ᵥ a).toNNReal := by
  set v : EuclideanSpace ℝ ι := toLp 2 a
  set L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ v
  have hL : (fun g : ι → ℝ => a ⬝ᵥ g) = L ∘ toLp 2 := by
    ext g
    simp [L, v, PiLp.inner_apply, dotProduct, mul_comm]
  have hn : ‖L‖ ^ 2 = a ⬝ᵥ a := by
    rw [show ‖L‖ = ‖v‖ from innerSL_apply_norm ℝ v, EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun i _ => by simp [v, pow_two]
  rw [hL, ← Measure.map_map L.continuous.measurable (by fun_prop), std, map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian, variance_dual_stdGaussian, hn]

lemma moment_one (k : ℕ) : ∫ x, x ^ (2 * k) ∂gaussianReal 0 1 = (Nat.doubleFactorial (2 * k - 1) : ℝ) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • x ^ (2 * k)
      = (√(2 * π))⁻¹ * (fun y : ℝ => y ^ ((2 * k : ℕ) : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ))) |x| := by
    intro x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [Real.rpow_natCast, Real.rpow_two, (even_two_mul k).pow_abs, sq_abs, mul_assoc, mul_comm (Real.exp _)]
    congr 3
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_comp_abs
    (f := fun y : ℝ => y ^ ((2 * k : ℕ) : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ))),
    integral_rpow_mul_exp_neg_mul_rpow two_pos (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) (by norm_num)]
  have e1 : (((2 * k : ℕ) : ℝ) + 1) / 2 = k + 1 / 2 := by push_cast; ring
  have e2 : (1 / 2 : ℝ) ^ (-(((2 * k : ℕ) : ℝ) + 1) / 2) = 2 ^ k * √2 := by
    rw [neg_div, e1, one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
      Real.rpow_add two_pos, Real.rpow_natCast, Real.sqrt_eq_rpow, one_div]
  rw [e2, e1, Real.Gamma_nat_add_half, Real.sqrt_mul zero_le_two]
  have : √2 ≠ 0 := by positivity
  have : √π ≠ 0 := by have := Real.pi_pos; positivity
  field_simp

lemma moment_std (a : ι → ℝ) (k : ℕ) :
    ∫ g, (a ⬝ᵥ g) ^ (2 * k) ∂std ι = (Nat.doubleFactorial (2 * k - 1) : ℝ) * (a ⬝ᵥ a) ^ k := by
  have a0 : 0 ≤ a ⬝ᵥ a := sum_nonneg fun i _ => mul_self_nonneg _
  have m : AEMeasurable (fun g : ι → ℝ => a ⬝ᵥ g) (std ι) :=
    (continuous_const.dotProduct continuous_id).measurable.aemeasurable
  have h := integral_map (μ := std ι) m (f := fun y : ℝ => y ^ (2 * k)) (by fun_prop)
  rw [← h, map_std_dot]
  have e : gaussianReal 0 (a ⬝ᵥ a).toNNReal = (gaussianReal 0 1).map (√(a ⬝ᵥ a) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt a0, a0]
  rw [e, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul, moment_one, pow_mul, Real.sq_sqrt a0, mul_comm]

lemma integrable_pow_std (a : ι → ℝ) (n : ℕ) : Integrable (fun g => (a ⬝ᵥ g) ^ n) (std ι) := by
  have m : AEMeasurable (fun g : ι → ℝ => a ⬝ᵥ g) (std ι) :=
    (continuous_const.dotProduct continuous_id).measurable.aemeasurable
  have h : Integrable (fun y : ℝ => y ^ n) ((std ι).map fun g => a ⬝ᵥ g) := by
    rw [map_std_dot]
    have h := (memLp_id_gaussianReal (μ := 0) (v := (a ⬝ᵥ a).toNNReal) (n : ℝ≥0)).integrable_norm_pow'
    refine h.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    simp
  exact h.comp_aemeasurable m

lemma wick_four (a : ι → ℝ) : ∫ g, (a ⬝ᵥ g) ^ 4 ∂std ι = 3 * (a ⬝ᵥ a) ^ 2 := by
  have h := moment_std a 2
  simpa [Nat.doubleFactorial] using h

lemma wick_six (a : ι → ℝ) : ∫ g, (a ⬝ᵥ g) ^ 6 ∂std ι = 15 * (a ⬝ᵥ a) ^ 3 := by
  have h := moment_std a 3
  simpa [Nat.doubleFactorial] using h

/-- `Y³ Y'³` as a combination of sixth powers of linear combinations of `Y` and `Y'`. -/
lemma cube_cube (y z : ℝ) : y ^ 3 * z ^ 3
    = -13 / 960 * ((y + z) ^ 6 - (y - z) ^ 6) + 1 / 120 * ((y + 2 * z) ^ 6 - (y - 2 * z) ^ 6)
      + -1 / 960 * ((y + 3 * z) ^ 6 - (y - 3 * z) ^ 6) := by ring

lemma comb_dot (a b g : ι → ℝ) (t : ℝ) : (a + t • b) ⬝ᵥ g = a ⬝ᵥ g + t * (b ⬝ᵥ g) := by
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]

lemma comb_sq (a b : ι → ℝ) (t : ℝ) :
    (a + t • b) ⬝ᵥ (a + t • b) = a ⬝ᵥ a + 2 * t * (a ⬝ᵥ b) + t ^ 2 * (b ⬝ᵥ b) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm b a]
  ring

lemma sixth_diff (a b : ι → ℝ) (t : ℝ) :
    Integrable (fun g => (a ⬝ᵥ g + t * (b ⬝ᵥ g)) ^ 6 - (a ⬝ᵥ g - t * (b ⬝ᵥ g)) ^ 6) (std ι) ∧
    ∫ g, ((a ⬝ᵥ g + t * (b ⬝ᵥ g)) ^ 6 - (a ⬝ᵥ g - t * (b ⬝ᵥ g)) ^ 6) ∂std ι
      = 15 * ((a ⬝ᵥ a + 2 * t * (a ⬝ᵥ b) + t ^ 2 * (b ⬝ᵥ b)) ^ 3
          - (a ⬝ᵥ a - 2 * t * (a ⬝ᵥ b) + t ^ 2 * (b ⬝ᵥ b)) ^ 3) := by
  have e1 : ∀ g, a ⬝ᵥ g + t * (b ⬝ᵥ g) = (a + t • b) ⬝ᵥ g := fun g => (comb_dot _ _ _ _).symm
  have e2 : ∀ g, a ⬝ᵥ g - t * (b ⬝ᵥ g) = (a + (-t) • b) ⬝ᵥ g := fun g => by rw [comb_dot]; ring
  simp_rw [e1, e2]
  have i1 := integrable_pow_std (a + t • b) 6
  have i2 := integrable_pow_std (a + (-t) • b) 6
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, wick_six, wick_six, comb_sq, comb_sq]
  ring

lemma wick_cube_cube (a b : ι → ℝ) :
    Integrable (fun g => (a ⬝ᵥ g) ^ 3 * (b ⬝ᵥ g) ^ 3) (std ι) ∧
    ∫ g, (a ⬝ᵥ g) ^ 3 * (b ⬝ᵥ g) ^ 3 ∂std ι
      = 9 * (a ⬝ᵥ a) * (b ⬝ᵥ b) * (a ⬝ᵥ b) + 6 * (a ⬝ᵥ b) ^ 3 := by
  obtain ⟨i1, h1⟩ := sixth_diff a b 1
  obtain ⟨i2, h2⟩ := sixth_diff a b 2
  obtain ⟨i3, h3⟩ := sixth_diff a b 3
  simp only [one_mul] at i1 h1
  simp_rw [cube_cube]
  have j1 := i1.const_mul (-13 / 960)
  have j2 := i2.const_mul (1 / 120)
  have j3 := i3.const_mul (-1 / 960)
  have j12 : Integrable (fun g => -13 / 960 * ((a ⬝ᵥ g + b ⬝ᵥ g) ^ 6 - (a ⬝ᵥ g - b ⬝ᵥ g) ^ 6)
      + 1 / 120 * ((a ⬝ᵥ g + 2 * (b ⬝ᵥ g)) ^ 6 - (a ⬝ᵥ g - 2 * (b ⬝ᵥ g)) ^ 6)) (std ι) := j1.add j2
  refine ⟨j12.add j3, ?_⟩
  rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul,
    h1, h2, h3]
  ring

end

end LargeDegrees.Constants
