module

public import HyperTours.Layers

/-!
# Exponential marks as half squared norms of planar Gaussian vectors
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace HyperTours
namespace Join

lemma lintegral_half_sq (φ : ℝ → ℝ≥0∞) :
    ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (r * Real.exp (-(r ^ 2 / 2))) * φ (r ^ 2 / 2)
      = ∫⁻ y in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-y)) * φ y := by
  have img : (fun r : ℝ => r ^ 2 / 2) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      have : (0:ℝ) < r := hr
      exact Set.mem_Ioi.2 (by positivity)
    · intro hy
      have hy' : (0:ℝ) < y := hy
      refine ⟨Real.sqrt (2 * y), Real.sqrt_pos.2 (by linarith), ?_⟩
      simp only [Real.sq_sqrt (show (0:ℝ) ≤ 2 * y by linarith)]
      ring
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi (0:ℝ))
    (f := fun r : ℝ => r ^ 2 / 2) (f' := fun r => r) measurableSet_Ioi
    (fun r _ => by
      have h1 := ((hasDerivAt_pow 2 r).div_const 2).hasDerivWithinAt (s := Set.Ioi (0:ℝ))
      have e : ((2:ℕ) : ℝ) * r ^ (2 - 1) / 2 = r := by norm_num
      rwa [e] at h1)
    (fun a ha b hb hab => by
      have h1 : (0:ℝ) < a := ha
      have h2 : (0:ℝ) < b := hb
      have h3 : a ^ 2 = b ^ 2 := by simp only at hab; linarith
      exact (pow_left_inj₀ h1.le h2.le two_ne_zero).1 h3)
    (fun y => ENNReal.ofReal (Real.exp (-y)) * φ y)
  rw [img] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr' : (0:ℝ) < r := hr
  rw [abs_of_pos hr', ENNReal.ofReal_mul hr'.le, mul_assoc]

/-- The half squared norm of a standard planar Gaussian vector is exponential of mean one. -/
lemma map_half_sq :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) / 2)
      = expMeasure 1 := by
  have hm : Measurable fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) / 2 := by fun_prop
  refine Measure.ext fun S hS => ?_
  set φ : ℝ → ℝ≥0∞ := S.indicator 1 with hφ
  have φm : Measurable φ := measurable_one.indicator hS
  have lhs : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) / 2) S
      = ∫⁻ p : ℝ × ℝ, (gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) * φ ((p.1 ^ 2 + p.2 ^ 2) / 2) := by
    rw [← lintegral_indicator_one hS, lintegral_map φm hm,
      gaussianReal_of_var_ne_zero 0 one_ne_zero,
      prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
      lintegral_withDensity_eq_lintegral_mul]
    · rfl
    · exact ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
        ((measurable_gaussianPDF 0 1).comp measurable_snd)
    · exact φm.comp hm
  have rhs : expMeasure 1 S
      = ∫⁻ y in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-y)) * φ y := by
    have e : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
    have em : Measurable (exponentialPDF 1) := by
      have : exponentialPDF 1 = fun x => ENNReal.ofReal (if 0 ≤ x then 1 * Real.exp (-(1 * x)) else 0) :=
        funext (exponentialPDF_eq 1)
      rw [this]
      exact (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).ennreal_ofReal
    rw [← lintegral_indicator_one hS, e, lintegral_withDensity_eq_lintegral_mul _ em φm,
      ← setLIntegral_congr Ioi_ae_eq_Ici.symm, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun x => ?_
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 hx), Pi.mul_apply, exponentialPDF_of_nonneg hx,
        one_mul, one_mul]
    · rw [Set.indicator_of_notMem (by simpa using hx), Pi.mul_apply,
        exponentialPDF_of_neg (not_le.1 hx), zero_mul]
  rw [lhs, rhs, ← lintegral_half_sq, ← lintegral_comp_polarCoord_symm]
  have dens : ∀ q ∈ polarCoord.target,
      ENNReal.ofReal q.1 • ((gaussianPDF 0 1 (polarCoord.symm q).1
          * gaussianPDF 0 1 (polarCoord.symm q).2)
        * φ (((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2) / 2))
      = (ENNReal.ofReal (q.1 * Real.exp (-(q.1 ^ 2 / 2))) * φ (q.1 ^ 2 / 2))
        * ENNReal.ofReal (2 * Real.pi)⁻¹ := by
    intro q hq
    have r0 : 0 < q.1 := by
      rw [polarCoord_target] at hq
      exact hq.1
    have sq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq q.2
      linear_combination q.1 ^ 2 * this
    rw [polarCoord_symm_apply]
    simp only [smul_eq_mul, sq]
    have pdf : gaussianPDF 0 1 (q.1 * Real.cos q.2) * gaussianPDF 0 1 (q.1 * Real.sin q.2)
        = ENNReal.ofReal (Real.exp (-(q.1 ^ 2 / 2))) * ENNReal.ofReal (2 * Real.pi)⁻¹ := by
      unfold gaussianPDF
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      unfold gaussianPDFReal
      rw [NNReal.coe_one, mul_one, mul_one, sub_zero, sub_zero, mul_mul_mul_comm, ← mul_inv,
        Real.mul_self_sqrt (by positivity), ← Real.exp_add, mul_comm (Real.exp _)]
      congr 2
      linear_combination (-1/2 : ℝ) * sq
    rw [pdf, ENNReal.ofReal_mul r0.le]
    ring
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet dens, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have gm : Measurable fun r : ℝ => ENNReal.ofReal (r * Real.exp (-(r ^ 2 / 2))) * φ (r ^ 2 / 2) :=
    (by fun_prop : Measurable fun r : ℝ => r * Real.exp (-(r ^ 2 / 2))).ennreal_ofReal.mul
      (φm.comp (by fun_prop))
  rw [lintegral_prod _ (by exact ((gm.comp measurable_fst).mul_const _).aemeasurable)]
  have inner : ∀ r : ℝ, ∫⁻ _ in Set.Ioo (-Real.pi) Real.pi,
      (ENNReal.ofReal (r * Real.exp (-(r ^ 2 / 2))) * φ (r ^ 2 / 2))
        * ENNReal.ofReal (2 * Real.pi)⁻¹
      = ENNReal.ofReal (r * Real.exp (-(r ^ 2 / 2))) * φ (r ^ 2 / 2) := by
    intro r
    rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one,
      mul_one]
  simp only [inner]

variable {E : Type*} [Fintype E]

/-- The marks built from Gaussian vectors. -/
noncomputable def Ymap (G : E ⊕ E → ℝ) (e : E) : ℝ := (G (.inl e) ^ 2 + G (.inr e) ^ 2) / 2

lemma continuous_Ymap : Continuous (Ymap (E := E)) := by unfold Ymap; fun_prop

lemma mp_Ymap : MeasurePreserving (Ymap (E := E)) (Measure.pi fun _ => gaussianReal 0 1)
    (Measure.pi fun _ => expMeasure 1) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have h1 := measurePreserving_sumPiEquivProdPi (fun _ : E ⊕ E => gaussianReal 0 1)
  have h2 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ E (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1)).symm
  have h3 : MeasurePreserving (fun (w : E → ℝ × ℝ) e => ((w e).1 ^ 2 + (w e).2 ^ 2) / 2)
      (Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1))
      (Measure.pi fun _ => expMeasure 1) :=
    measurePreserving_pi _ _ fun _ => ⟨by fun_prop, map_half_sq⟩
  exact h3.comp (h2.comp h1)

end Join
end HyperTours
