module

public import DesignCount.Identify
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section

/-!
# Integration by parts for the Gaussian law

The law of the statement is the law of the block sums of a Gaussian vector with a density. Integration
by parts for this density gives a recurrence for the moments of four coordinates (`stein`).
-/

namespace DesignCount

open MeasureTheory ProbabilityTheory Matrix Filter

noncomputable section

variable {t q n : ℕ} {p : ℝ}

/-- The law of the statement. -/
def law (t q n : ℕ) (p : ℝ) : Measure (EuclideanSpace ℝ (Blocks q n)) :=
  multivariateGaussian 0 ((p * (1 - p))⁻¹ • projection t q n)

/-- The covariance of two coordinates. -/
def covar (t q n : ℕ) (p : ℝ) (B C : Blocks q n) : ℝ := (p * (1 - p))⁻¹ * projection t q n B C

instance : IsProbabilityMeasure (law t q n p) := by unfold law; infer_instance

/-- A monomial in four coordinates. -/
def mono (B C D E : Blocks q n) (a b c d : ℕ) (x : EuclideanSpace ℝ (Blocks q n)) : ℝ :=
  x B ^ a * x C ^ b * x D ^ c * x E ^ d

theorem mono_continuous (B C D E : Blocks q n) (a b c d : ℕ) : Continuous (mono B C D E a b c d) := by
  unfold mono; fun_prop

theorem mono_integrable (B C D E : Blocks q n) (a b c d : ℕ) :
    Integrable (mono B C D E a b c d) (law t q n p) := by
  have h : Integrable (fun x : EuclideanSpace ℝ (Blocks q n) => ‖x‖ ^ (a + b + c + d))
      (law t q n p) := by
    have : IsGaussian (law t q n p) := by unfold law; infer_instance
    exact (IsGaussian.memLp_id (law t q n p) (a + b + c + d : ℕ) (by simp)).integrable_norm_pow'
  refine h.mono' (mono_continuous ..).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have k : ∀ B, ‖x B‖ ≤ ‖x‖ := fun B => PiLp.norm_apply_le x B
  simp only [mono, norm_mul, norm_pow, pow_add]
  gcongr <;> exact k _

theorem quad_line {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (x v : ι → ℝ) : HasDerivAt (fun s : ℝ => quad M (x + s • v)) (2 * (x ⬝ᵥ M *ᵥ v)) 0 := by
  have hs : v ⬝ᵥ M *ᵥ x = x ⬝ᵥ M *ᵥ v := by
    have hT : Mᵀ = M := by
      have := hM.isHermitian.eq
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have e : (fun s : ℝ => quad M (x + s • v)) =
      fun s => quad M x + s * (2 * (x ⬝ᵥ M *ᵥ v)) + s ^ 2 * quad M v := by
    funext s
    simp only [quad, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hs]
    ring
  rw [e]
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const (2 * (x ⬝ᵥ M *ᵥ v))).const_add (quad M x)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (quad M v))
  have h' : HasDerivAt (fun s : ℝ => quad M x + s * (2 * (x ⬝ᵥ M *ᵥ v)) + s ^ 2 * quad M v) _ 0 := h
  convert h' using 1
  simp

/-- Integrability against the density. -/
theorem weight_integrable (hv : 0 < p * (1 - p)) (hP : (gramMat t q n p).PosDef)
    {G : EuclideanSpace ℝ (Blocks q n) → ℝ} (hG : Integrable G (law t q n p)) :
    Integrable fun θ : Blocks t n → ℝ =>
      Real.exp (-(quad (gramMat t q n p) θ) / 2) * G (sums q θ) := by
  have hZ : 0 < mass t q n p := gauss_pos hP
  rw [law, ← law_eq hv hP] at hG
  have h₁ := hG.comp_measurable sums_continuous.measurable
  rw [gaussLaw, integrable_withDensity_iff_integrable_smul' density_measurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h₁
  refine (h₁.const_mul (mass t q n p)).congr (Eventually.of_forall fun θ => ?_)
  simp only [Function.comp_apply, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- Expectations of real functions. -/
theorem integral_weight (hv : 0 < p * (1 - p)) (hP : (gramMat t q n p).PosDef)
    {G : EuclideanSpace ℝ (Blocks q n) → ℝ} (hG : Continuous G) :
    ∫ x, G x ∂(law t q n p) = (mass t q n p)⁻¹ *
      ∫ θ, Real.exp (-(quad (gramMat t q n p) θ) / 2) * G (sums q θ) := by
  have h := integral_law hv hP (F := fun x => (G x : ℂ)) (by fun_prop)
  have h' : ∀ θ : Blocks t n → ℝ,
      ((Real.exp (-(quad (gramMat t q n p) θ) / 2) : ℝ) : ℂ) * (G (sums q θ) : ℂ) =
      ((Real.exp (-(quad (gramMat t q n p) θ) / 2) * G (sums q θ) : ℝ) : ℂ) := fun θ => by push_cast; rfl
  simp_rw [h'] at h
  rw [integral_complex_ofReal, integral_complex_ofReal] at h
  exact_mod_cast h

/-- The direction which represents a coordinate. -/
def dual (t q n : ℕ) (p : ℝ) (B : Blocks q n) : Blocks t n → ℝ :=
  (gramMat t q n p)⁻¹ *ᵥ fun a => incidence t q n B a

theorem realSum_eq (x : Blocks t n → ℝ) (B : Blocks q n) :
    realSum x B = (fun a => incidence t q n B a) ⬝ᵥ x := by
  simp [realSum, incidence, dotProduct]

theorem realSum_dual (hv : 0 < p * (1 - p)) (hP : (gramMat t q n p).PosDef) (B C : Blocks q n) :
    realSum (dual t q n p B) C = covar t q n p C B := by
  have hGp := incidence_gram_posDef hv hP
  have hinv : (gramMat t q n p)⁻¹ =
      (p * (1 - p))⁻¹ • ((incidence t q n)ᵀ * incidence t q n)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [gramMat, smul_mul_smul_comm, mul_inv_cancel₀ hv.ne', one_smul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hGp.det_pos.ne')]
  rw [realSum_eq, dual, hinv, smul_mulVec, dotProduct_smul, covar, projection, smul_eq_mul]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply]

theorem realSum_line (x v : Blocks t n → ℝ) (B : Blocks q n) (s : ℝ) :
    realSum (x + s • v) B = realSum x B + s * realSum v B := by
  simp only [realSum_eq, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- **Integration by parts.** -/
theorem stein (hv : 0 < p * (1 - p)) (hP : (gramMat t q n p).PosDef) (B C D E : Blocks q n)
    (a b c d : ℕ) :
    ∫ x, mono B C D E (a + 1) b c d x ∂(law t q n p) =
      a * covar t q n p B B * ∫ x, mono B C D E (a - 1) b c d x ∂(law t q n p) +
      b * covar t q n p C B * ∫ x, mono B C D E a (b - 1) c d x ∂(law t q n p) +
      c * covar t q n p D B * ∫ x, mono B C D E a b (c - 1) d x ∂(law t q n p) +
      d * covar t q n p E B * ∫ x, mono B C D E a b c (d - 1) x ∂(law t q n p) := by
  set M := gramMat t q n p with hM
  set w := dual t q n p B with hw
  let G' : EuclideanSpace ℝ (Blocks q n) → ℝ := fun x =>
    a * covar t q n p B B * mono B C D E (a - 1) b c d x +
    b * covar t q n p C B * mono B C D E a (b - 1) c d x +
    c * covar t q n p D B * mono B C D E a b (c - 1) d x +
    d * covar t q n p E B * mono B C D E a b c (d - 1) x
  have i₁ := (mono_integrable (t := t) (p := p) B C D E (a - 1) b c d).const_mul
    (a * covar t q n p B B)
  have i₂ := (mono_integrable (t := t) (p := p) B C D E a (b - 1) c d).const_mul
    (b * covar t q n p C B)
  have i₃ := (mono_integrable (t := t) (p := p) B C D E a b (c - 1) d).const_mul
    (c * covar t q n p D B)
  have i₄ := (mono_integrable (t := t) (p := p) B C D E a b c (d - 1)).const_mul
    (d * covar t q n p E B)
  have hG' : Integrable G' (law t q n p) := ((i₁.add i₂).add i₃).add i₄
  have cG' : Continuous G' := by
    have := mono_continuous B C D E
    simp only [G']
    fun_prop
  have e : ∫ x, G' x ∂(law t q n p) = _ :=
    (integral_add ((i₁.add i₂).add i₃) i₄).trans (congrArg₂ (· + ·)
      ((integral_add (i₁.add i₂) i₃).trans (congrArg₂ (· + ·) (integral_add i₁ i₂) rfl)) rfl)
  simp only [integral_const_mul] at e
  rw [← e, integral_weight hv hP (mono_continuous ..), integral_weight hv hP cG']
  congr 1
  have hgrad : ∀ θ : Blocks t n → ℝ, θ ⬝ᵥ M *ᵥ w = realSum θ B := by
    intro θ
    rw [hw, dual, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne'),
      one_mulVec, realSum_eq, dotProduct_comm]
  have d₁ : ∀ θ, HasLineDerivAt ℝ (fun θ => Real.exp (-(quad M θ) / 2))
      (-(Real.exp (-(quad M θ) / 2) * realSum θ B)) θ w := by
    intro θ
    have h := ((quad_line hP θ w).neg.div_const 2).exp
    have h' : HasLineDerivAt ℝ (fun θ => Real.exp (-(quad M θ) / 2)) _ θ w := h
    convert h' using 1
    rw [hgrad]; simp; ring
  have d₂ : ∀ θ, HasLineDerivAt ℝ (fun θ => mono B C D E a b c d (sums q θ)) (G' (sums q θ)) θ w := by
    intro θ
    have l : ∀ F : Blocks q n, HasDerivAt (fun s : ℝ => realSum (θ + s • w) F)
        (covar t q n p F B) 0 := by
      intro F
      simp only [realSum_line]
      rw [hw, realSum_dual hv hP]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (covar t q n p F B)).const_add (realSum θ F)
    have h := ((((l B).pow a).mul ((l C).pow b)).mul ((l D).pow c)).mul ((l E).pow d)
    have h' : HasLineDerivAt ℝ (fun θ => mono B C D E a b c d (sums q θ)) _ θ w := h
    convert h' using 1
    simp only [G', mono, sums, zero_smul, add_zero, Pi.mul_apply, Pi.pow_apply]
    ring
  have j₁ : Integrable fun θ : Blocks t n → ℝ => Real.exp (-(quad M θ) / 2) *
      mono B C D E a b c d (sums q θ) := weight_integrable hv hP (mono_integrable ..)
  have j₂ : Integrable fun θ : Blocks t n → ℝ => Real.exp (-(quad M θ) / 2) * G' (sums q θ) :=
    weight_integrable hv hP hG'
  have j₃ : Integrable fun θ : Blocks t n → ℝ => Real.exp (-(quad M θ) / 2) *
      mono B C D E (a + 1) b c d (sums q θ) := weight_integrable hv hP (mono_integrable ..)
  have e₃ : ∀ θ : Blocks t n → ℝ, -(Real.exp (-(quad M θ) / 2) * realSum θ B) *
      mono B C D E a b c d (sums q θ) =
      -(Real.exp (-(quad M θ) / 2) * mono B C D E (a + 1) b c d (sums q θ)) := by
    intro θ; simp only [mono, sums]; ring
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Blocks t n → ℝ))) (v := w) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun θ => Real.exp (-(quad M θ) / 2))
    (f' := fun θ => -(Real.exp (-(quad M θ) / 2) * realSum θ B))
    (g := fun θ => mono B C D E a b c d (sums q θ)) (g' := fun θ => G' (sums q θ))
    (by simp only [ContinuousLinearMap.mul_apply', e₃]; exact j₃.neg)
    (by simpa only [ContinuousLinearMap.mul_apply'] using j₂)
    (by simpa only [ContinuousLinearMap.mul_apply'] using j₁)
    (fun θ _ => d₁ θ) (fun θ _ => d₂ θ)
  simp only [ContinuousLinearMap.mul_apply', e₃, integral_neg, neg_neg] at key
  exact key.symm

end

end DesignCount
