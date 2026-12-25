module

public import Mathlib

@[expose] public section

/-!
# Gaussian facts: moments, completing the square, explicit realisation of a complex covariance
-/

namespace BoundedDegree.Local.Polymers

open Finset Complex MeasureTheory ProbabilityTheory
open scoped Real Classical Matrix

noncomputable section

abbrev γ : Measure ℝ := gaussianReal 0 1

lemma int_exp (a : ℂ) : ∫ y, cexp (a * y) ∂γ = cexp (a ^ 2 / 2) := by
  have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) a
  simp only [complexMGF, id] at h
  rw [h]
  simp

lemma integral_γ_density (f : ℝ → ℂ) :
    ∫ y, f y ∂γ = ((√(2 * π))⁻¹ : ℝ) * ∫ y : ℝ, cexp (-(y : ℂ) ^ 2 / 2) * f y := by
  rw [γ, integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [gaussianPDFReal, Complex.real_smul, NNReal.coe_one, mul_one, sub_zero]
  push_cast
  ring

/-- `∫ exp (b y²)` under the standard Gaussian, `Re b < 1/2`, shifted linearly. -/
lemma int_quad (l a σ : ℂ) (h : 0 < (1 + l * σ ^ 2).re) :
    ∫ y : ℝ, cexp (l / 2 * (a + I * σ * y) ^ 2) ∂γ
      = cexp (-(Complex.log (1 + l * σ ^ 2)) / 2) * cexp (l * a ^ 2 / (2 * (1 + l * σ ^ 2))) := by
  set w := 1 + l * σ ^ 2 with hw
  have w0 : w ≠ 0 := fun e => by rw [e] at h; simp at h
  have hb : (-(w / 2)).re < 0 := by
    rw [Complex.neg_re, show w / 2 = ((1/2 : ℝ) : ℂ) * w by push_cast; ring, Complex.re_ofReal_mul]
    linarith
  have e : ∀ y : ℝ, cexp (-(y : ℂ) ^ 2 / 2) * cexp (l / 2 * (a + I * σ * y) ^ 2)
      = cexp (-(w / 2) * (y : ℂ) ^ 2 + (I * σ * l * a) * y + l * a ^ 2 / 2) := by
    intro y
    rw [← Complex.exp_add]
    congr 1
    rw [hw]
    linear_combination (l * σ ^ 2 * (y:ℂ) ^ 2 / 2) * Complex.I_sq
  rw [integral_γ_density]
  simp only [e]
  rw [integral_cexp_quadratic hb]
  have h1 : (π : ℂ) / - -(w / 2) = ((2 * π : ℝ) : ℂ) * w⁻¹ := by
    push_cast; field_simp
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have argw : w.arg ≠ π := by
    intro c
    rw [Complex.arg_eq_pi_iff] at c
    linarith [c.1]
  have h3 : (((2 * π : ℝ) : ℂ) * w⁻¹) ^ (1 / 2 : ℂ)
      = (√(2 * π) : ℂ) * cexp (-(Complex.log w) / 2) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast h2π.ne') (inv_ne_zero w0)),
      Complex.log_ofReal_mul h2π (inv_ne_zero w0), Complex.log_inv w argw, add_mul, Complex.exp_add]
    congr 1
    · have : (√(2 * π) : ℝ) = Real.exp (Real.log (2 * π) / 2) := by
        rw [Real.exp_half, Real.exp_log h2π]
      rw [this, Complex.ofReal_exp]
      congr 1; push_cast; ring
    · congr 1; ring
  rw [h1, h3]
  have hs : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 h2π).ne'
  have h4 : l * a ^ 2 / 2 - (I * σ * l * a) ^ 2 / (4 * -(w / 2)) = l * a ^ 2 / (2 * w) := by
    have e2 : (I * σ * l * a) ^ 2 = -(σ ^ 2 * l ^ 2 * a ^ 2) := by
      linear_combination (σ ^ 2 * l ^ 2 * a ^ 2) * Complex.I_sq
    rw [e2]
    field_simp
    rw [hw]; ring
  rw [h4]
  push_cast
  field_simp

/-- `∫ e^{c y²} ≤ √2` for `c ≤ 1/4`. -/
lemma int_exp_sq {c : ℝ} (hc : c ≤ 1 / 4) :
    Integrable (fun y => Real.exp (c * y ^ 2)) γ ∧ ∫ y, Real.exp (c * y ^ 2) ∂γ ≤ 2 := by
  have hb : 0 < 1 / 2 - c := by linarith
  have e : ∀ y : ℝ, gaussianPDFReal 0 1 y • Real.exp (c * y ^ 2)
      = (√(2 * π))⁻¹ * Real.exp (-(1 / 2 - c) * y ^ 2) := by
    intro y
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hi : Integrable (fun y => Real.exp (c * y ^ 2)) γ := by
    rw [γ, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    refine ((integrable_exp_neg_mul_sq hb).const_mul (√(2 * π))⁻¹).congr
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [toReal_gaussianPDF]
    exact (e y).symm
  refine ⟨hi, ?_⟩
  rw [γ, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [e]
  rw [integral_const_mul, integral_gaussian]
  have h2π : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  rw [inv_mul_le_iff₀ h2π]
  have h4 : √(2 * π * 4) = √(2 * π) * 2 := by
    rw [Real.sqrt_mul (by positivity), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_iff₀ hb]
  have := Real.pi_pos
  nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Completing the square -/

/-- Orthogonal invariance of the product Gaussian. -/
lemma pi_rotate (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (F : (V → ℝ) → ℂ) (hF : Continuous F) :
    ∫ z, F z ∂(Measure.pi fun _ : V => γ)
      = ∫ y, F (fun v => ∑ k, y k * b k v) ∂(Measure.pi fun _ : V => γ) := by
  have h1 : stdGaussian (EuclideanSpace ℝ V)
      = (Measure.pi fun _ : V => γ).map (WithLp.toLp 2) := (map_pi_eq_stdGaussian).symm
  have h2 := stdGaussian_eq_map_pi_orthonormalBasis b
  have hG : Continuous fun x : EuclideanSpace ℝ V => F x.ofLp := hF.comp (by fun_prop)
  have a : ∫ x, F x.ofLp ∂stdGaussian (EuclideanSpace ℝ V)
      = ∫ z, F z ∂(Measure.pi fun _ : V => γ) := by
    rw [h1, integral_map (Continuous.aemeasurable (by fun_prop)) hG.aestronglyMeasurable]
  have c : ∫ x, F x.ofLp ∂stdGaussian (EuclideanSpace ℝ V)
      = ∫ y, F (fun v => ∑ k, y k * b k v) ∂(Measure.pi fun _ : V => γ) := by
    rw [h2, integral_map (Continuous.aemeasurable (by fun_prop)) hG.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show F (∑ i, y i • b i).ofLp = _
    congr 1
    funext v
    simp [WithLp.ofLp_sum, Finset.sum_apply]
  rw [← a, c]

lemma ortho (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (k l : V) :
    ∑ u, b k u * b l u = if k = l then 1 else 0 := by
  have h := orthonormal_iff_ite.1 b.orthonormal k l
  rw [PiLp.inner_apply] at h
  rw [← h]
  exact sum_congr rfl fun u _ => by simp [mul_comm]

/-- `Σ = ∑ λ_k p_k p_kᵀ`. -/
def specMat (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (l : V → ℂ) (u v : V) : ℂ :=
  ∑ k, l k * b k u * b k v

lemma specMat_quad (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (l : V → ℂ) (z : V → ℂ) :
    ∑ u, ∑ v, specMat b l u v * z u * z v = ∑ k, l k * (∑ u, (b k u : ℂ) * z u) ^ 2 := by
  have e : ∀ k, l k * (∑ u, (b k u : ℂ) * z u) ^ 2
      = ∑ u, ∑ v, l k * b k u * b k v * z u * z v := by
    intro k
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by ring
  simp only [e, specMat, sum_mul]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

lemma complete_square (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (μ : V → ℝ) (t V0 σ : ℂ)
    (hσ : σ ^ 2 = V0) (hsmall : ∀ k, ‖t * V0 * μ k‖ ≤ 1 / 2) (η : V → ℂ) :
    ∫ z, cexp ((1 / 2) * ∑ u, ∑ v, specMat b (fun k => t * μ k / (1 - t * V0 * μ k)) u v
          * (η u + I * σ * z u) * (η v + I * σ * z v)) ∂(Measure.pi fun _ : V => γ)
      = cexp ((∑ k, Complex.log (1 - t * V0 * μ k)) / 2)
        * cexp (t / 2 * ∑ k, μ k * (∑ u, (b k u : ℂ) * η u) ^ 2) := by
  set l : V → ℂ := fun k => t * μ k / (1 - t * V0 * μ k) with hl
  set a : V → ℂ := fun k => ∑ u, (b k u : ℂ) * η u with ha
  rw [pi_rotate b]
  swap
  · fun_prop
  have q : ∀ y : V → ℝ, cexp ((1 / 2) * ∑ u, ∑ v, specMat b l u v
        * (η u + I * σ * ((∑ k, y k * b k u : ℝ) : ℂ)) * (η v + I * σ * ((∑ k, y k * b k v : ℝ) : ℂ)))
      = ∏ k, cexp (l k / 2 * (a k + I * σ * y k) ^ 2) := by
    intro y
    rw [specMat_quad b l (fun u => η u + I * σ * ((∑ k, y k * b k u : ℝ) : ℂ)), ← Complex.exp_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have : ∑ u, (b k u : ℂ) * (η u + I * σ * ((∑ k', y k' * b k' u : ℝ) : ℂ)) = a k + I * σ * y k := by
      have o : ∑ u, b k u * (∑ k', y k' * b k' u) = y k := by
        simp only [mul_sum]
        rw [sum_comm]
        have : ∀ k', ∑ u, b k u * (y k' * b k' u) = y k' * ∑ u, b k u * b k' u := fun k' => by
          rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
        simp only [this, ortho, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
      have o' : ∑ u, (b k u : ℂ) * ((∑ k', y k' * b k' u : ℝ) : ℂ) = (y k : ℂ) := by
        exact_mod_cast o
      rw [ha, ← o', mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by ring
    rw [this]; ring
  simp only [q]
  rw [integral_fintype_prod_eq_prod (fun k (y : ℝ) => cexp (l k / 2 * (a k + I * σ * y) ^ 2))
    (μ := fun _ => γ)]
  have one : ∀ k, ∫ y : ℝ, cexp (l k / 2 * (a k + I * σ * y) ^ 2) ∂γ
      = cexp (Complex.log (1 - t * V0 * μ k) / 2) * cexp (t / 2 * (μ k * a k ^ 2)) := by
    intro k
    have hn := hsmall k
    have re : 0 < (1 - t * V0 * μ k).re := by
      have := (Complex.abs_re_le_norm (t * V0 * μ k)).trans hn
      rw [abs_le] at this
      rw [Complex.sub_re, Complex.one_re]; linarith [this.2]
    have z0 : (1 - t * V0 * μ k) ≠ 0 := fun e => by rw [e] at re; simp at re
    have w : 1 + l k * σ ^ 2 = (1 - t * V0 * μ k)⁻¹ := by
      simp only [hl, hσ]
      rw [div_mul_eq_mul_div, inv_eq_one_div, eq_div_iff z0, add_mul, div_mul_cancel₀ _ z0]
      ring
    have rew : 0 < (1 + l k * σ ^ 2).re := by
      rw [w, Complex.inv_re]
      exact div_pos re (Complex.normSq_pos.2 z0)
    have argz : (1 - t * V0 * μ k).arg ≠ π := by
      intro c
      rw [Complex.arg_eq_pi_iff] at c
      linarith [c.1]
    rw [int_quad _ _ _ rew, w, Complex.log_inv _ argz, neg_neg]
    congr 2
    simp only [hl]
    generalize hw : 1 - t * V0 * μ k = w' at z0 ⊢
    field_simp
  simp only [one]
  rw [prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum, sum_div, mul_sum]

/-! ## Explicit realisation of a complex symmetric covariance -/

/-- `δ P_X + s Q_X / 2`, normalised. -/
def half (X : Finset V) (δ : ℝ) (s : ℂ) (Q : V → V → ℂ) (v u : V) : ℂ :=
  if v ∈ X ∧ u ∈ X then ((if v = u then (δ : ℂ) else 0) + s * Q v u / 2) / (√(2 * δ) : ℝ) else 0

/-- The realisation `w = M y₀ + i M' y₁`. -/
def wr (X : Finset V) (δ : ℝ) (Q : V → V → ℂ) (y : V × Fin 2 → ℝ) (v : V) : ℂ :=
  ∑ u, (half X δ 1 Q v u * y (u, 0) + I * half X δ (-1) Q v u * y (u, 1))

lemma wr_out (X : Finset V) (δ : ℝ) (Q : V → V → ℂ) (y) {v : V} (hv : v ∉ X) : wr X δ Q y v = 0 := by
  unfold wr half
  simp [hv]

lemma continuous_wr (X : Finset V) (δ : ℝ) (Q : V → V → ℂ) (v : V) :
    Continuous fun y : V × Fin 2 → ℝ => wr X δ Q y v := by unfold wr; fun_prop

lemma half_apply (X : Finset V) {δ : ℝ} (s : ℂ) (Q : V → V → ℂ) (z : V → ℂ) {v : V} (hv : v ∈ X) :
    ∑ u, half X δ s Q v u * z u
      = (δ * z v + s / 2 * ∑ u, Q v u * (if u ∈ X then z u else 0)) / (√(2 * δ) : ℝ) := by
  have e : ∀ u, half X δ s Q v u * z u = ((if v = u then (δ:ℂ) * z u else 0)
      + s / 2 * (Q v u * (if u ∈ X then z u else 0))) / (√(2 * δ) : ℝ) := by
    intro u
    unfold half
    by_cases hu : u ∈ X
    · rw [if_pos ⟨hv, hu⟩, if_pos hu]
      split_ifs <;> ring
    · have : v ≠ u := fun c => hu (c ▸ hv)
      rw [if_neg (fun c => hu c.2), if_neg hu, if_neg this]
      ring
  simp only [e, ← sum_div, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true]

lemma half_symm (X : Finset V) (δ : ℝ) (s : ℂ) {Q : V → V → ℂ} (hs : ∀ u v, Q u v = Q v u) (u v : V) :
    half X δ s Q u v = half X δ s Q v u := by
  unfold half
  by_cases h : u ∈ X ∧ v ∈ X
  · rw [if_pos h, if_pos h.symm, hs u v]
    by_cases e : u = v
    · subst e; rfl
    · rw [if_neg e, if_neg (Ne.symm e)]
  · rw [if_neg h, if_neg fun c => h c.symm]

/-- The realisation has the Laplace transform `exp (½ ζᵀ Q_X ζ)`. -/
lemma realise (X : Finset V) {δ : ℝ} (hδ : 0 < δ) {Q : V → V → ℂ} (hs : ∀ u v, Q u v = Q v u)
    (ζ : V → ℂ) :
    ∫ y, cexp (∑ v, ζ v * wr X δ Q y v) ∂(Measure.pi fun _ : V × Fin 2 => γ)
      = cexp ((1 / 2) * ∑ u ∈ X, ∑ v ∈ X, Q u v * ζ u * ζ v) := by
  set c : V × Fin 2 → ℂ := fun p =>
    (if p.2 = 0 then 1 else I) * ∑ v, half X δ (if p.2 = 0 then 1 else -1) Q p.1 v * ζ v with hc
  have e : ∀ y : V × Fin 2 → ℝ, cexp (∑ v, ζ v * wr X δ Q y v) = ∏ p, cexp (c p * y p) := by
    intro y
    rw [← Complex.exp_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hc, if_true, one_ne_zero, if_false, one_mul, wr, mul_sum, sum_mul,
      sum_add_distrib, mul_add]
    congr 1
    · rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
        rw [half_symm X δ 1 hs u v]; ring
    · rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
        rw [half_symm X δ (-1) hs u v]; ring
  simp only [e]
  rw [integral_fintype_prod_eq_prod (fun p (y : ℝ) => cexp (c p * y)) (μ := fun _ => γ)]
  simp only [int_exp]
  rw [← Complex.exp_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  have per : ∀ u, ∑ i : Fin 2, c (u, i) ^ 2 / 2
      = if u ∈ X then (1 / 2) * ∑ v ∈ X, Q u v * ζ u * ζ v else 0 := by
    intro u
    simp only [Fin.sum_univ_two, hc, if_true, one_ne_zero, if_false, one_mul]
    split_ifs with hu
    swap
    · simp [half, hu]
    rw [half_apply X 1 Q ζ hu, half_apply X (-1) Q ζ hu]
    have q : ∑ v, Q u v * (if v ∈ X then ζ v else 0) = ∑ v ∈ X, Q u v * ζ v := by
      simp only [mul_ite, mul_zero, sum_ite_mem, univ_inter]
    have q' : ∑ v ∈ X, Q u v * ζ u * ζ v = ζ u * ∑ v ∈ X, Q u v * ζ v := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    rw [q, q']
    set T := ∑ v ∈ X, Q u v * ζ v
    have sq2 : ((√(2 * δ) : ℝ) : ℂ) ^ 2 = 2 * δ := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
    have d0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    rw [mul_pow, I_sq, div_pow, div_pow, sq2]
    field_simp
    ring
  simp only [per]
  rw [sum_ite_mem, univ_inter, mul_sum]

lemma norm_wr_sq (X : Finset V) {δ : ℝ} (hδ : 0 < δ) {Q : V → V → ℂ}
    (hQ : ∀ x : V → ℂ, ∑ u, ‖∑ v, Q u v * x v‖ ^ 2 ≤ δ ^ 2 * ∑ v, ‖x v‖ ^ 2) (y : V × Fin 2 → ℝ) :
    ∑ v, ‖wr X δ Q y v‖ ^ 2 ≤ 9 / 4 * δ * ∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) := by
  have key : ∀ (s : ℂ), ‖s‖ = 1 → ∀ z : V → ℝ,
      ∑ v, ‖∑ u, half X δ s Q v u * (z u : ℂ)‖ ^ 2 ≤ 9 / 8 * δ * ∑ u ∈ X, z u ^ 2 := by
    intro s hs z
    set z' : V → ℂ := fun u => if u ∈ X then (z u : ℂ) else 0 with hz'
    have nz : ∑ u, ‖z' u‖ ^ 2 = ∑ u ∈ X, z u ^ 2 := by
      simp only [hz', apply_ite norm, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sum_ite_mem, univ_inter, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 : ∀ v, ‖∑ u, half X δ s Q v u * (z u : ℂ)‖ ^ 2
        ≤ (3 / 2 * δ ^ 2 * ‖z' v‖ ^ 2 + 3 / 4 * ‖∑ u, Q v u * z' u‖ ^ 2) / (2 * δ) := by
      intro v
      by_cases hv : v ∈ X
      swap
      · rw [sum_eq_zero fun u _ => by rw [half, if_neg (fun c => hv c.1), zero_mul]]
        rw [norm_zero, zero_pow two_ne_zero]
        positivity
      rw [half_apply X s Q (fun u => (z u : ℂ)) hv]
      have e1 : (z v : ℂ) = z' v := by simp [hz', hv]
      rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (by positivity)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have t : ‖(δ:ℂ) * z' v + s / 2 * ∑ u, Q v u * z' u‖
          ≤ δ * ‖z' v‖ + 1 / 2 * ‖∑ u, Q v u * z' u‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_div, hs, Complex.norm_of_nonneg hδ.le, Complex.norm_two]
      refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
      nlinarith [sq_nonneg (δ * ‖z' v‖ - ‖∑ u, Q v u * z' u‖)]
    refine (sum_le_sum fun v _ => h1 v).trans ?_
    rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, div_le_iff₀ (by positivity), ← nz]
    have := hQ z'
    nlinarith
  have h2 : ∀ v, ‖wr X δ Q y v‖ ^ 2 ≤ 2 * ‖∑ u, half X δ 1 Q v u * (y (u, 0) : ℂ)‖ ^ 2
      + 2 * ‖∑ u, half X δ (-1) Q v u * (y (u, 1) : ℂ)‖ ^ 2 := by
    intro v
    have e : wr X δ Q y v = ∑ u, half X δ 1 Q v u * (y (u, 0) : ℂ)
        + I * ∑ u, half X δ (-1) Q v u * (y (u, 1) : ℂ) := by
      rw [wr, sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun u _ => by ring
    have t : ‖wr X δ Q y v‖ ≤ ‖∑ u, half X δ 1 Q v u * (y (u, 0) : ℂ)‖
        + ‖∑ u, half X δ (-1) Q v u * (y (u, 1) : ℂ)‖ := by
      rw [e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul I, Complex.norm_I, one_mul]
    refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
    nlinarith [sq_nonneg (‖∑ u, half X δ 1 Q v u * (y (u, 0) : ℂ)‖
      - ‖∑ u, half X δ (-1) Q v u * (y (u, 1) : ℂ)‖)]
  refine (sum_le_sum fun v _ => h2 v).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  have a := key 1 norm_one fun u => y (u, 0)
  have b := key (-1) (by simp) fun u => y (u, 1)
  linarith

/-- Gaussian integral of `exp (¼ (y₀² + y₁²))` over the coordinates of `X`. -/
lemma int_exp_sq_pi (X : Finset V) :
    Integrable (fun y : V × Fin 2 → ℝ => Real.exp (∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4))
        (Measure.pi fun _ => γ) ∧
      ∫ y : V × Fin 2 → ℝ, Real.exp (∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4)
        ∂(Measure.pi fun _ => γ) ≤ 4 ^ X.card := by
  set c : V × Fin 2 → ℝ := fun p => if p.1 ∈ X then 1 / 4 else 0 with hc
  have e : ∀ y : V × Fin 2 → ℝ, Real.exp (∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4)
      = ∏ p, Real.exp (c p * y p ^ 2) := by
    intro y
    rw [← Real.exp_sum, Fintype.sum_prod_type]
    congr 1
    have : ∀ u, ∑ i : Fin 2, c (u, i) * y (u, i) ^ 2
        = if u ∈ X then (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4 else 0 := by
      intro u
      simp only [Fin.sum_univ_two, hc]
      split_ifs <;> ring
    simp only [this, sum_ite_mem, univ_inter]
  have hc4 : ∀ p, c p ≤ 1 / 4 := fun p => by simp only [hc]; split_ifs <;> norm_num
  simp only [e]
  refine ⟨Integrable.fintype_prod (μ := fun _ => γ) (f := fun p (y : ℝ) => Real.exp (c p * y ^ 2))
    fun p => (int_exp_sq (hc4 p)).1, ?_⟩
  rw [integral_fintype_prod_eq_prod (fun p (y : ℝ) => Real.exp (c p * y ^ 2)) (μ := fun _ => γ)]
  have each : ∀ p, ∫ y, Real.exp (c p * y ^ 2) ∂γ ≤ if p.1 ∈ X then 2 else 1 := by
    intro p
    split_ifs with h
    · exact (int_exp_sq (hc4 p)).2
    · simp [hc, h]
  refine (prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    fun p _ => each p).trans (le_of_eq ?_)
  rw [Fintype.prod_prod_type]
  have : ∀ u : V, ∏ i : Fin 2, (if (u, i).1 ∈ X then (2:ℝ) else 1) = if u ∈ X then 4 else 1 := by
    intro u
    simp only [Fin.prod_univ_two]
    split_ifs <;> norm_num
  simp only [this, prod_ite_mem, univ_inter, prod_const]

end

end BoundedDegree.Local.Polymers
