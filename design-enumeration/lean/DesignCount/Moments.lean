module

public import DesignCount.Integral

@[expose] public section

/-!
# The Gaussian law of the block sums

Under the law with density proportional to `exp (-v |A θ|² / 2)` the vector `A θ` of block sums is
Gaussian with covariance `v⁻¹ A (Aᵀ A)⁻¹ Aᵀ` (`law_eq`). So the formal moments in the statement of
the main theorem are ordinary integrals over the space of the variables (`integral_law`).
-/

namespace DesignCount

open MeasureTheory ProbabilityTheory Matrix Filter

noncomputable section

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- The Fourier transform of a Gaussian function. -/
theorem gauss_fourier (hM : M.PosDef) (c : ι → ℝ) :
    ∫ x : ι → ℝ, Complex.exp (((-(quad M x) / 2 : ℝ) : ℂ) + ((c ⬝ᵥ x : ℝ) : ℂ) * Complex.I) =
      ((∫ x, Real.exp (-(quad M x) / 2) : ℝ) : ℂ) * Complex.exp ((-(c ⬝ᵥ M⁻¹ *ᵥ c) / 2 : ℝ) : ℂ) := by
  obtain ⟨B, hn, hd, hB, hq⟩ := exists_factor hM
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hn
  set c' : ι → ℝ := (B⁻¹)ᵀ *ᵥ c with hc'
  have h₁ : ∀ x, c ⬝ᵥ x = c' ⬝ᵥ (B *ᵥ x) := by
    intro x
    rw [hc', mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul B hu,
      one_mulVec]
  have h₂ : c ⬝ᵥ M⁻¹ *ᵥ c = ∑ i, c' i ^ 2 := by
    rw [hB, Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← mulVec_mulVec, ← hc', dotProduct_mulVec,
      ← mulVec_transpose, ← hc']
    simp only [dotProduct, sq]
  let g : (ι → ℝ) → ℂ := fun y =>
    Complex.exp (-(1 / 2 : ℂ) * ∑ i, (y i : ℂ) ^ 2 + ∑ i, (c' i * Complex.I) * y i)
  have hg : Continuous g := by fun_prop
  have e : ∀ x : ι → ℝ, Complex.exp (((-(quad M x) / 2 : ℝ) : ℂ) + ((c ⬝ᵥ x : ℝ) : ℂ) * Complex.I) =
      g (toLin' B x) := by
    intro x
    simp only [g, toLin'_apply]
    rw [h₁, hq]
    congr 1
    simp only [dotProduct]
    push_cast
    rw [Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hm : Measurable (toLin' B) := (toLin' B).continuous_of_finiteDimensional.measurable
  have key : ∀ f : (ι → ℝ) → ℂ, Continuous f →
      ∫ x, f (toLin' B x) = ((|B.det|⁻¹ : ℝ) : ℂ) * ∫ y, f y := by
    intro f hf
    rw [← integral_map_of_stronglyMeasurable hm hf.stronglyMeasurable,
      Real.map_matrix_volume_pi_eq_smul_volume_pi hn, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, Complex.real_smul]
  have hgi : ∀ b : ι → ℝ, ∫ y : ι → ℝ, Complex.exp (-(1 / 2 : ℂ) * ∑ i, (y i : ℂ) ^ 2 +
      ∑ i, (b i * Complex.I) * y i) = (Real.pi / (1 / 2 : ℂ)) ^ (Fintype.card ι / 2 : ℂ) *
        Complex.exp (-(∑ i, (b i : ℂ) ^ 2) / 2) := by
    intro b
    rw [GaussianFourier.integral_cexp_neg_mul_sum_add (by norm_num) fun i => (b i : ℂ) * Complex.I]
    congr 2
    simp only [mul_pow, Complex.I_sq, mul_neg, mul_one, Finset.sum_neg_distrib]
    ring
  have hgauss : ((∫ x, Real.exp (-(quad M x) / 2) : ℝ) : ℂ) =
      ((|B.det|⁻¹ : ℝ) : ℂ) * (Real.pi / (1 / 2 : ℂ)) ^ (Fintype.card ι / 2 : ℂ) := by
    rw [← integral_complex_ofReal]
    have e' : ∀ x : ι → ℝ, ((Real.exp (-(quad M x) / 2) : ℝ) : ℂ) =
        (fun y : ι → ℝ => Complex.exp (-(1 / 2 : ℂ) * ∑ i, (y i : ℂ) ^ 2 +
          ∑ i, (((0 : ι → ℝ) i : ℂ) * Complex.I) * y i)) (toLin' B x) := by
      intro x
      simp only [toLin'_apply, Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
      rw [hq]
      push_cast
      congr 1; ring
    have k₀ := key (fun y : ι → ℝ => Complex.exp (-(1 / 2 : ℂ) * ∑ i, (y i : ℂ) ^ 2 +
      ∑ i, (((0 : ι → ℝ) i : ℂ) * Complex.I) * y i)) (by fun_prop)
    rw [hgi] at k₀
    refine (integral_congr_ae (Eventually.of_forall e')).trans (k₀.trans ?_)
    simp
  simp_rw [e]
  rw [key g hg, hgauss, hgi, h₂, mul_assoc]
  congr 3
  push_cast
  ring

end General

variable {t q n : ℕ} {p : ℝ}

/-- The vector of block sums, as a point of a Euclidean space. -/
def sums (q : ℕ) (θ : Blocks t n → ℝ) : EuclideanSpace ℝ (Blocks q n) :=
  WithLp.toLp 2 fun B => realSum θ B

theorem realSum_continuous (B : Blocks q n) : Continuous fun θ : Blocks t n → ℝ => realSum θ B := by
  unfold realSum
  refine continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact continuous_apply a
  · exact continuous_const

theorem sums_continuous : Continuous (sums (t := t) (n := n) q) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun B => realSum_continuous B)

/-- The Gaussian law of the variables. -/
def gaussLaw (t q n : ℕ) (p : ℝ) : Measure (Blocks t n → ℝ) :=
  volume.withDensity fun θ =>
    ENNReal.ofReal (Real.exp (-(quad (gramMat t q n p) θ) / 2) / mass t q n p)

theorem density_measurable : Measurable fun θ : Blocks t n → ℝ =>
    ENNReal.ofReal (Real.exp (-(quad (gramMat t q n p) θ) / 2) / mass t q n p) := by
  refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
  exact (Real.continuous_exp.comp ((quad_continuous _).neg.div_const 2)).div_const _

theorem integral_gaussLaw (hP : (gramMat t q n p).PosDef) (F : (Blocks t n → ℝ) → ℂ) :
    ∫ θ, F θ ∂(gaussLaw t q n p) = ((mass t q n p : ℝ) : ℂ)⁻¹ *
      ∫ θ, ((Real.exp (-(quad (gramMat t q n p) θ) / 2) : ℝ) : ℂ) * F θ := by
  have hZ : 0 < mass t q n p := gauss_pos hP
  rw [gaussLaw, integral_withDensity_eq_integral_toReal_smul density_measurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  push_cast
  ring

theorem gaussLaw_finite (hP : (gramMat t q n p).PosDef) :
    IsFiniteMeasure (gaussLaw t q n p) := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact ((gauss_integrable hP).div_const _).hasFiniteIntegral

theorem incidence_gram_posDef (hv : 0 < p * (1 - p)) (hP : (gramMat t q n p).PosDef) :
    ((incidence t q n).transpose * incidence t q n).PosDef := by
  have : (incidence t q n).transpose * incidence t q n = (p * (1 - p))⁻¹ • gramMat t q n p := by
    rw [gramMat, smul_smul, inv_mul_cancel₀ hv.ne', one_smul]
  rw [this]
  exact hP.smul (inv_pos.mpr hv)

/-- **The law of the block sums.** -/
theorem law_eq (hv : 0 < p * (1 - p)) (hP : (gramMat t q n p).PosDef) :
    (gaussLaw t q n p).map (sums q) =
      multivariateGaussian 0 ((p * (1 - p))⁻¹ • projection t q n) := by
  have hfin := gaussLaw_finite hP
  have hGp := incidence_gram_posDef hv hP
  set A := incidence t q n with hA
  have hS : ((p * (1 - p))⁻¹ • projection t q n).PosSemidef := by
    refine PosSemidef.smul ?_ (inv_pos.mpr hv).le
    have := hGp.inv.posSemidef.mul_mul_conjTranspose_same A
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hZ : 0 < mass t q n p := gauss_pos hP
  have hfm : IsFiniteMeasure ((gaussLaw t q n p).map (sums q)) := by infer_instance
  refine Measure.ext_of_charFun ?_
  funext s
  rw [charFun_multivariateGaussian hS, charFun_apply,
    integral_map sums_continuous.measurable.aemeasurable (by fun_prop), integral_gaussLaw hP]
  set c : Blocks t n → ℝ := Aᵀ *ᵥ (WithLp.ofLp s) with hc
  have h₁ : ∀ θ : Blocks t n → ℝ, Inner.inner ℝ (sums q θ) s = c ⬝ᵥ θ := by
    intro θ
    rw [hc, mulVec_transpose, ← dotProduct_mulVec]
    simp only [PiLp.inner_apply, sums, dotProduct, hA, incidence_mulVec]
    exact Finset.sum_congr rfl fun B _ => by simp
  have h₂ := gauss_fourier hP c
  have h₃ : ∀ θ : Blocks t n → ℝ, ((Real.exp (-(quad (gramMat t q n p) θ) / 2) : ℝ) : ℂ) *
      Complex.exp ((Inner.inner ℝ (sums q θ) s : ℝ) * Complex.I) =
      Complex.exp (((-(quad (gramMat t q n p) θ) / 2 : ℝ) : ℂ) + ((c ⬝ᵥ θ : ℝ) : ℂ) * Complex.I) := by
    intro θ
    rw [h₁, Complex.exp_add, Complex.ofReal_exp]
  simp_rw [h₃]
  rw [h₂]
  change ((mass t q n p : ℝ) : ℂ)⁻¹ * (((mass t q n p : ℝ) : ℂ) * _) = _
  rw [inv_mul_cancel_left₀ (by exact_mod_cast hZ.ne')]
  have h₄ : c ⬝ᵥ (gramMat t q n p)⁻¹ *ᵥ c =
      WithLp.ofLp s ⬝ᵥ ((p * (1 - p))⁻¹ • projection t q n) *ᵥ WithLp.ofLp s := by
    have hinv : (gramMat t q n p)⁻¹ = (p * (1 - p))⁻¹ • (Aᵀ * A)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [gramMat, smul_mul_smul_comm, mul_inv_cancel₀ hv.ne', one_smul,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hGp.det_pos.ne')]
    rw [hinv, projection, ← hA, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul]
    congr 1
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (WithLp.ofLp s), ← mulVec_transpose, ← hc]
  rw [h₄]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  push_cast
  ring

/-- Expectations for the Gaussian law of the statement. -/
theorem integral_law (hv : 0 < p * (1 - p)) (hP : (gramMat t q n p).PosDef)
    {F : EuclideanSpace ℝ (Blocks q n) → ℂ} (hF : Continuous F) :
    ∫ x, F x ∂(multivariateGaussian 0 ((p * (1 - p))⁻¹ • projection t q n)) =
      ((mass t q n p : ℝ) : ℂ)⁻¹ *
        ∫ θ, ((Real.exp (-(quad (gramMat t q n p) θ) / 2) : ℝ) : ℂ) * F (sums q θ) := by
  rw [← law_eq hv hP, integral_map sums_continuous.measurable.aemeasurable
    hF.aestronglyMeasurable, integral_gaussLaw hP]

end

end DesignCount
