module

public import HyperTours.Named

/-!
# Gaussian concentration of Lipschitz functions (Maurey–Pisier argument)

The constant is `2 / π ^ 2`, enough for `GaussianConcentration`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace HyperTours
namespace Join

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma integrable_exp_norm (c : ℝ) :
    Integrable (fun x : E => Real.exp (c * ‖x‖)) (stdGaussian E) := by
  obtain ⟨C, hC, h⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  refine (h.const_mul (Real.exp (c ^ 2 / (4 * C)))).mono' (by fun_prop)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : 0 ≤ (2 * C * ‖x‖ - c) ^ 2 / (4 * C) := by positivity
  have h2 : (2 * C * ‖x‖ - c) ^ 2 / (4 * C) = C * ‖x‖ ^ 2 - c * ‖x‖ + c ^ 2 / (4 * C) := by
    field_simp
    ring
  linarith

lemma integral_exp_dual (L : StrongDual ℝ E) (s : ℝ) :
    ∫ y, Real.exp (s * L y) ∂stdGaussian E = Real.exp (s ^ 2 * ‖L‖ ^ 2 / 2) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at h
  have h1 : ∫ y, Real.exp (s * L y) ∂stdGaussian E
      = mgf id ((stdGaussian E).map L) s := by
    unfold mgf
    rw [integral_map L.continuous.aemeasurable (by fun_prop)]
    rfl
  rw [h1, h, mgf_id_gaussianReal]
  simp only [zero_mul, zero_add, Real.coe_toNNReal _ (sq_nonneg _)]
  ring_nf

lemma integrable_lipschitz {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    Integrable f (stdGaussian E) := by
  have h1 : Integrable (fun x : E => ‖x‖) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm
  refine ((integrable_const |f 0|).add (h1.const_mul K)).mono'
    hf.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have := hf.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at this
  have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  linarith

/-- The moment generating function of a Lipschitz function of a standard Gaussian vector. -/
lemma mgf_bound (hac : stdGaussian E ≪ (volume : Measure E)) {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (l : ℝ) :
    Integrable (fun x => Real.exp (l * (f x - ∫ y, f y ∂stdGaussian E))) (stdGaussian E) ∧
      ∫ x, Real.exp (l * (f x - ∫ y, f y ∂stdGaussian E)) ∂stdGaussian E
        ≤ Real.exp (l ^ 2 * Real.pi ^ 2 * K ^ 2 / 8) := by
  set μ := stdGaussian E with hμ
  set m := ∫ y, f y ∂μ with hm
  have fi : Integrable f μ := integrable_lipschitz hf
  have growth : ∀ x, |f x| ≤ |f 0| + K * ‖x‖ := by
    intro x
    have := hf.dist_le_mul x 0
    rw [Real.dist_eq, dist_zero_right] at this
    have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  have fc : Continuous f := hf.continuous
  have i1 : Integrable (fun x => Real.exp (l * (f x - m))) μ := by
    refine ((integrable_exp_norm (|l| * K)).const_mul (Real.exp (|l| * (|f 0| + |m|)))).mono'
      (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    have h1 := abs_sub (f x) m
    have h2 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add (growth x) le_rfl))
      (abs_nonneg l)
    nlinarith
  refine ⟨i1, ?_⟩
  -- the two variables
  set ν2 := μ.prod μ with hν2
  have pair : ∀ c : ℝ, Integrable (fun q : E × E => Real.exp (c * ‖q.1‖ + c * ‖q.2‖)) ν2 := by
    intro c
    simp only [Real.exp_add]
    exact (integrable_exp_norm c).mul_prod (integrable_exp_norm c)
  set F : E × E → ℝ := fun q => Real.exp (l * (f q.2 - f q.1)) with hF
  have iF : Integrable F ν2 := by
    refine (pair (|l| * K)).mono' (by fun_prop) (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    have h1 := hf.dist_le_mul q.2 q.1
    rw [Real.dist_eq, dist_eq_norm] at h1
    have h2 := norm_sub_le q.2 q.1
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg))
      (abs_nonneg l)
    nlinarith
  have step1 : ∫ x, Real.exp (l * (f x - m)) ∂μ ≤ ∫ q, F q ∂ν2 := by
    rw [integral_prod_symm F iF]
    refine integral_mono i1 iF.integral_prod_right fun y => ?_
    have iy : Integrable (fun x => l * (f y - f x)) μ := ((integrable_const _).sub fi).const_mul l
    have iey : Integrable (fun x => Real.exp (l * (f y - f x))) μ := by
      have e : (fun x => Real.exp (l * (f y - f x)))
          = fun x => Real.exp (l * (f y - m)) * Real.exp ((-l) * (f x - m)) := by
        funext x; rw [← Real.exp_add]; ring_nf
      rw [e]
      refine Integrable.const_mul ?_ _
      refine ((integrable_exp_norm (|l| * K)).const_mul (Real.exp (|l| * (|f 0| + |m|)))).mono'
        (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_neg]
      have h1 := abs_sub (f x) m
      have h2 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add (growth x) le_rfl))
        (abs_nonneg l)
      nlinarith
    have J := convexOn_exp.map_integral_le (μ := μ) (f := fun x => l * (f y - f x))
      Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) iy iey
    have e : ∫ x, l * (f y - f x) ∂μ = l * (f y - m) := by
      rw [integral_const_mul, integral_sub (integrable_const _) fi, integral_const, probReal_univ,
        one_smul]
    rwa [e] at J
  -- differentiation along rotations
  set s := l * Real.pi / 2 with hs
  set G : E × E → ℝ := fun q => Real.exp (s * fderiv ℝ f q.1 q.2) with hG
  have Dbound : ∀ x y, |s * fderiv ℝ f x y| ≤ |s| * K * ‖y‖ := by
    intro x y
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  have Gm : Measurable G := by
    have h1 : Measurable fun q : E × E => (fderiv ℝ f q.1, q.2) :=
      ((measurable_fderiv ℝ f).comp measurable_fst).prodMk measurable_snd
    have h2 : Measurable fun p : (E →L[ℝ] ℝ) × E => p.1 p.2 :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.measurable
    exact Real.measurable_exp.comp ((h2.comp h1).const_mul s)
  have Gle : ∀ q : E × E, ‖G q‖ ≤ Real.exp (|s| * K * ‖q.2‖) := by
    intro q
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (Dbound _ _))
  have iG : Integrable G ν2 := by
    refine (pair (|s| * K)).mono' Gm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    refine (Gle q).trans (Real.exp_le_exp.2 ?_)
    have : 0 ≤ |s| * K * ‖q.1‖ := by positivity
    linarith
  have EG : ∫ q, G q ∂ν2 ≤ Real.exp (s ^ 2 * K ^ 2 / 2) := by
    rw [integral_prod G iG]
    have each : ∀ x, ∫ y, G (x, y) ∂μ ≤ Real.exp (s ^ 2 * K ^ 2 / 2) := by
      intro x
      change ∫ y, Real.exp (s * fderiv ℝ f x y) ∂μ ≤ _
      rw [hμ, integral_exp_dual]
      refine Real.exp_le_exp.2 ?_
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hf) 2
      have := mul_le_mul_of_nonneg_left this (sq_nonneg s)
      linarith
    have := integral_mono iG.integral_prod_left (integrable_const _) each
    rwa [integral_const, probReal_univ, one_smul] at this
  set I := Set.Ioc (0:ℝ) (Real.pi / 2) with hI
  have vI : volume I = ENNReal.ofReal (Real.pi / 2) := by rw [hI, Real.volume_Ioc, sub_zero]
  have vI0 : volume I ≠ 0 := by
    rw [vI, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have vIt : volume I ≠ ⊤ := by rw [vI]; exact ENNReal.ofReal_ne_top
  set U : Measure ℝ := volume[|I] with hU
  have : IsProbabilityMeasure U := cond_isProbabilityMeasure_of_finite vI0 vIt
  set R : ℝ → E × E → E × E := fun θ q => ContinuousLinearMap.rotation θ q with hR
  have Rc : Continuous fun p : (E × E) × ℝ => R p.2 p.1 := by
    have e : (fun p : (E × E) × ℝ => R p.2 p.1) = fun p =>
        (Real.cos p.2 • p.1.1 + Real.sin p.2 • p.1.2,
          - Real.sin p.2 • p.1.1 + Real.cos p.2 • p.1.2) := rfl
    rw [e]; fun_prop
  have inv : ∀ θ, ν2.map (R θ) = ν2 := fun θ =>
    IsGaussian.map_rotation_eq_self (μ := μ) (by rw [hμ]; exact integral_id_stdGaussian) θ
  have Rm : ∀ θ, Measurable (R θ) := fun θ => (ContinuousLinearMap.rotation θ).continuous.measurable
  have normR : ∀ θ q, ‖(R θ q).2‖ ≤ ‖q.1‖ + ‖q.2‖ := by
    intro θ q
    change ‖- Real.sin θ • q.1 + Real.cos θ • q.2‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_neg, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have iGR : Integrable (fun p : (E × E) × ℝ => G (R p.2 p.1)) (ν2.prod U) := by
    refine ((pair (|s| * K)).comp_fst U).mono' (Gm.comp Rc.measurable).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    refine (Gle _).trans (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_mul_of_nonneg_left (normR p.2 p.1) (show 0 ≤ |s| * K by positivity)
    linarith
  -- almost everywhere differentiability
  have diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x := hac.ae_le (hf.ae_differentiableAt (μ := volume))
  have diffθ : ∀ θ, ∀ᵐ q ∂ν2, DifferentiableAt ℝ f (R θ q).1 := by
    intro θ
    have h1 : ∀ᵐ q ∂ν2, DifferentiableAt ℝ f q.1 :=
      Measure.quasiMeasurePreserving_fst.ae diff
    rw [← inv θ] at h1
    exact ae_of_ae_map (Rm θ).aemeasurable h1
  have diff2 : ∀ᵐ q ∂ν2, ∀ᵐ θ ∂(volume : Measure ℝ), DifferentiableAt ℝ f (R θ q).1 := by
    have hm' : MeasurableSet {p : (E × E) × ℝ | DifferentiableAt ℝ f (R p.2 p.1).1} :=
      (measurableSet_of_differentiableAt ℝ f).preimage (continuous_fst.comp Rc).measurable
    exact (Measure.ae_ae_comm (μ := ν2) (ν := volume)
      (p := fun q θ => DifferentiableAt ℝ f (R θ q).1) hm').2 (ae_of_all _ diffθ)
  have step2 : ∀ᵐ q ∂ν2, F q ≤ ∫ θ, G (R θ q) ∂U := by
    filter_upwards [diff2] with q hq
    set X : ℝ → E := fun θ => Real.cos θ • q.1 + Real.sin θ • q.2 with hX
    have XL : LipschitzWith (‖q.1‖₊ + ‖q.2‖₊) X := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      have e : X a - X b = (Real.cos a - Real.cos b) • q.1 + (Real.sin a - Real.sin b) • q.2 := by
        simp only [hX, sub_smul]; abel
      have c := Real.lipschitzWith_cos.dist_le_mul a b
      have d := Real.lipschitzWith_sin.dist_le_mul a b
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at c d
      rw [dist_eq_norm, e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, NNReal.coe_add, coe_nnnorm,
        coe_nnnorm, add_mul]
      rw [mul_comm ‖q.1‖, mul_comm ‖q.2‖]
      exact add_le_add (mul_le_mul_of_nonneg_right c (norm_nonneg _))
        (mul_le_mul_of_nonneg_right d (norm_nonneg _))
    have gL := hf.comp XL
    have der : ∀ θ, DifferentiableAt ℝ f (R θ q).1 →
        deriv (f ∘ X) θ = fderiv ℝ f (R θ q).1 (R θ q).2 := by
      intro θ hθ
      have h1 : HasDerivAt X (-Real.sin θ • q.1 + Real.cos θ • q.2) θ :=
        ((Real.hasDerivAt_cos θ).smul_const q.1).add ((Real.hasDerivAt_sin θ).smul_const q.2)
      exact (hθ.hasFDerivAt.comp_hasDerivAt θ h1).deriv
    have ftc := (gL.lipschitzOnWith.absolutelyContinuousOnInterval
      (a := 0) (b := Real.pi / 2)).integral_deriv_eq_sub
    have X0 : X 0 = q.1 := by simp [hX]
    have X1 : X (Real.pi / 2) = q.2 := by simp [hX]
    rw [Function.comp_apply, Function.comp_apply, X0, X1,
      intervalIntegral.integral_of_le (by positivity)] at ftc
    -- Jensen on the interval
    set h : ℝ → ℝ := fun θ => s * deriv (f ∘ X) θ with hh
    have hb : ∀ θ, ‖h θ‖ ≤ |s| * (K * (‖q.1‖₊ + ‖q.2‖₊ : ℝ≥0)) := by
      intro θ
      simp only [hh, norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.norm_eq_abs, ← NNReal.coe_mul]
      exact norm_deriv_le_of_lipschitz gL
    have hmeas : Measurable h := (measurable_deriv _).const_mul s
    have ih : Integrable h U :=
      Integrable.of_bound hmeas.aestronglyMeasurable _ (ae_of_all _ hb)
    have ieh : Integrable (fun θ => Real.exp (h θ)) U := by
      refine Integrable.of_bound (Real.measurable_exp.comp hmeas).aestronglyMeasurable
        (Real.exp (|s| * (K * (‖q.1‖₊ + ‖q.2‖₊ : ℝ≥0)))) (ae_of_all _ fun θ => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb θ))
    have J := convexOn_exp.map_integral_le (μ := U) (f := h) Real.continuous_exp.continuousOn
      isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) ih ieh
    have eh : ∫ θ, h θ ∂U = l * (f q.2 - f q.1) := by
      rw [hU, ProbabilityTheory.cond, integral_smul_measure, hh, integral_const_mul, ftc, vI,
        ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hs]
      field_simp
    rw [eh] at J
    refine J.trans (le_of_eq (integral_congr_ae ?_))
    have : ∀ᵐ θ ∂U, DifferentiableAt ℝ f (R θ q).1 :=
      (cond_absolutelyContinuous (μ := volume) (s := I)).ae_le hq
    filter_upwards [this] with θ hθ
    simp only [hh, hG, der θ hθ]
  have step3 : ∫ q, F q ∂ν2 ≤ Real.exp (s ^ 2 * K ^ 2 / 2) := by
    have h1 := integral_mono_ae iF iGR.integral_prod_left step2
    have h2 : ∫ q, ∫ θ, G (R θ q) ∂U ∂ν2 = ∫ q, G q ∂ν2 := by
      rw [integral_integral_swap (f := fun q θ => G (R θ q)) iGR]
      have h3 : ∀ θ, ∫ q, G (R θ q) ∂ν2 = ∫ q, G q ∂ν2 := by
        intro θ
        rw [← integral_map (Rm θ).aemeasurable Gm.aestronglyMeasurable, inv θ]
      simp only [h3, integral_const, probReal_univ, one_smul]
    exact h1.trans (h2.le.trans EG)
  refine step1.trans (step3.trans (le_of_eq ?_))
  rw [hs]; ring_nf

end

/-- The standard Gaussian law is below Lebesgue measure. -/
lemma gaussian_le_volume : gaussianReal 0 1 ≤ (volume : Measure ℝ) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  conv_rhs => rw [← withDensity_one (μ := (volume : Measure ℝ))]
  refine withDensity_mono (ae_of_all _ fun x => ?_)
  unfold gaussianPDF
  rw [Pi.one_apply, ENNReal.ofReal_le_one]
  unfold gaussianPDFReal
  have h1 : (1:ℝ) ≤ Real.sqrt (2 * Real.pi * (1:ℝ≥0)) := by
    rw [Real.one_le_sqrt, NNReal.coe_one, mul_one]
    have := Real.pi_gt_three
    linarith
  have h2 : Real.exp (-(x - 0) ^ 2 / (2 * (1:ℝ≥0))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  exact mul_le_one₀ (inv_le_one_of_one_le₀ h1) (Real.exp_pos _).le h2

lemma pi_gaussian_ac_fin : ∀ n : ℕ,
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) ≪ Measure.pi fun _ : Fin n => (volume : Measure ℝ)
  | 0 => by
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | n+1 => by
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0).symm
    have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0).symm
    rw [← h1.map_eq, ← h2.map_eq]
    exact (gaussian_le_volume.absolutelyContinuous.prod (pi_gaussian_ac_fin n)).map h1.measurable

/-- A product of standard Gaussian laws is absolutely continuous. -/
lemma pi_gaussian_ac (κ : Type*) [Fintype κ] :
    (Measure.pi fun _ : κ => gaussianReal 0 1) ≪ (volume : Measure (κ → ℝ)) := by
  have e := (Fintype.equivFin κ).symm
  have h1 := measurePreserving_piCongrLeft (fun _ : κ => gaussianReal 0 1) e
  have h2 := measurePreserving_piCongrLeft (fun _ : κ => (volume : Measure ℝ)) e
  rw [volume_pi, ← h1.map_eq, ← h2.map_eq]
  exact (pi_gaussian_ac_fin _).map h1.measurable

theorem gaussianConcentration : GaussianConcentration := by
  refine ⟨2 / Real.pi ^ 2, by positivity, fun κ _ f K hK hf => ?_⟩
  set E := EuclideanSpace ℝ κ
  set γ := Measure.pi fun _ : κ => gaussianReal 0 1 with hγ
  have mp : MeasurePreserving (WithLp.toLp 2 : (κ → ℝ) → E) γ (stdGaussian E) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hac : stdGaussian E ≪ (volume : Measure E) := by
    rw [← mp.map_eq, ← (PiLp.volume_preserving_toLp κ).map_eq]
    exact (pi_gaussian_ac κ).map (by fun_prop)
  set g : E → ℝ := fun x => f x.ofLp with hg
  have gL : LipschitzWith K.toNNReal g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ hK.le, dist_eq_norm, EuclideanSpace.norm_eq]
    refine (hf _ _).trans (le_of_eq ?_)
    congr 2
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
  have me : MeasurableEmbedding (WithLp.toLp 2 : (κ → ℝ) → E) :=
    (MeasurableEquiv.toLp 2 (κ → ℝ)).measurableEmbedding
  have eg : ∀ x : κ → ℝ, g (WithLp.toLp 2 x) = f x := fun _ => rfl
  have fint : Integrable f γ :=
    (mp.integrable_comp_emb me).2 (integrable_lipschitz gL)
  have mean : ∫ y, f y ∂γ = ∫ x, g x ∂stdGaussian E := by
    rw [← mp.integral_comp me]
  refine ⟨fint, fun t ht => ?_⟩
  set m := ∫ y, f y ∂γ with hm
  set l := 4 * t / (Real.pi ^ 2 * K ^ 2) with hl
  have l0 : 0 ≤ l := by positivity
  obtain ⟨i1, b1⟩ := mgf_bound hac gL l
  rw [← mean] at i1 b1
  have i2 : Integrable (fun x => Real.exp (l * (f x - m))) γ :=
    (mp.integrable_comp_emb me).2 i1
  have b2 : ∫ x, Real.exp (l * (f x - m)) ∂γ
      ≤ Real.exp (l ^ 2 * Real.pi ^ 2 * K ^ 2 / 8) := by
    rw [Real.coe_toNNReal _ hK.le] at b1
    refine le_trans (le_of_eq ?_) b1
    exact mp.integral_comp me (fun x => Real.exp (l * (g x - m)))
  have ch := measure_ge_le_exp_mul_mgf (μ := γ) (X := fun x => f x - m) t l0 i2
  refine ch.trans ?_
  unfold mgf
  refine (mul_le_mul_of_nonneg_left b2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 (le_of_eq ?_)
  have h1 : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2 : K ≠ 0 := hK.ne'
  rw [hl]
  field_simp
  ring

end Join
end HyperTours
