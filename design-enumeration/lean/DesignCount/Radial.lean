module

public import DesignCount.Holomorphic

@[expose] public section

/-!
# Radial primitives, logarithms and determinants

The radial primitive of `f` is `x ↦ ∫₀¹ (f (s x) - f 0) ds / s`. It solves the equation
`D h x x = f x - f 0` and its partial derivatives are not larger than those of `f`. It also gives
the logarithm of a holomorphic function without zeros on a ball, in particular of `det (1 + A)`
for `‖A‖ < 1`.
-/

namespace DesignCount

open Metric Set Filter Topology MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The radial primitive. -/
def radial (f : E → ℂ) (x : E) : ℂ := ∫ s in (0 : ℝ)..1, (f ((s : ℂ) • x) - f 0) / s

theorem smul_mem {ρ : ℝ} {x : E} (hx : x ∈ ball (0 : E) ρ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s : ℂ) • x ∈ ball (0 : E) ρ := by
  rw [mem_ball_zero_iff] at hx ⊢
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hx

variable [FiniteDimensional ℂ E] {f : E → ℂ} {ρ : ℝ} {x : E}

theorem ray_continuous (hf : DifferentiableOn ℂ f (ball 0 ρ)) (hx : x ∈ ball (0 : E) ρ) :
    ContinuousOn (fun s : ℝ => fderiv ℂ f ((s : ℂ) • x)) (Icc 0 1) :=
  (fderiv_differentiableOn isOpen_ball hf).continuousOn.comp (by fun_prop)
    fun _ hs => smul_mem hx hs

theorem radial_hasFDerivAt (hf : DifferentiableOn ℂ f (ball 0 ρ)) (hx : x ∈ ball (0 : E) ρ) :
    HasFDerivAt (radial f) (∫ s in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • x)) x := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨ρ₁, h₁, h₂⟩ := exists_between (mem_ball_zero_iff.mp hx)
  have hsub : closedBall (0 : E) ρ₁ ⊆ ball 0 ρ := closedBall_subset_ball h₂
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) ρ₁).exists_bound_of_continuousOn
    ((fderiv_differentiableOn isOpen_ball hf).continuousOn.mono hsub)
  have hx₁ : x ∈ ball (0 : E) ρ₁ := mem_ball_zero_iff.mpr h₁
  have hder : ∀ y ∈ ball (0 : E) ρ₁, ∀ s ∈ Ioc (0 : ℝ) 1,
      HasFDerivAt (fun y => (f ((s : ℂ) • y) - f 0) / s) (fderiv ℂ f ((s : ℂ) • y)) y := by
    intro y hy s hs
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
    have h := (hf.differentiableAt (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall
      (smul_mem hy (Ioc_subset_Icc_self hs)))))).hasFDerivAt
    have h' := (h.comp y ((hasFDerivAt_id y).const_smul (s : ℂ))).sub_const (f 0)
    have h'' := h'.const_smul (s : ℂ)⁻¹
    refine (h''.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · ext v
      simp [hs']
    · simp [div_eq_inv_mul]
  have hcts : ∀ y ∈ ball (0 : E) ρ₁,
      ContinuousOn (fun s : ℝ => (f ((s : ℂ) • y) - f 0) / s) (Ioc 0 1) := by
    intro y hy
    refine ContinuousOn.div ?_ (by fun_prop) fun s hs => by exact_mod_cast hs.1.ne'
    refine ContinuousOn.sub (hf.continuousOn.comp (by fun_prop) fun s hs => ?_) continuousOn_const
    exact hsub (ball_subset_closedBall (smul_mem hy (Ioc_subset_Icc_self hs)))
  have hsize : ∀ s ∈ Ioc (0 : ℝ) 1, ‖(f ((s : ℂ) • x) - f 0) / s‖ ≤ M * ‖x‖ := by
    intro s hs
    have h := (convex_ball (0 : E) ρ₁).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) (f := f)
      (C := M) (x := 0) (y := (s : ℂ) • x)
      (fun y hy => hf.differentiableAt (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hy))))
      (fun y hy => hM y (ball_subset_closedBall hy))
      (mem_ball_self ((norm_nonneg x).trans_lt h₁)) (smul_mem hx₁ (Ioc_subset_Icc_self hs))
    rw [sub_zero, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1.le] at h
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.1.le, div_le_iff₀ hs.1]
    linarith
  have hrad : radial f = fun y => ∫ s in Ioc (0 : ℝ) 1, (f ((s : ℂ) • y) - f 0) / s :=
    funext fun y => intervalIntegral.integral_of_le zero_le_one
  rw [hrad, intervalIntegral.integral_of_le zero_le_one]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun y s => (f ((s : ℂ) • y) - f 0) / s)
    (F' := fun y s => fderiv ℂ f ((s : ℂ) • y)) (bound := fun _ => M)
    (isOpen_ball.mem_nhds hx₁) ?_ ?_ ?_ ?_ (integrable_const _) ?_
  · filter_upwards [isOpen_ball.mem_nhds hx₁] with y hy
    exact (hcts y hy).aestronglyMeasurable measurableSet_Ioc
  · refine Integrable.of_bound ((hcts x hx₁).aestronglyMeasurable measurableSet_Ioc) (M * ‖x‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hsize s hs
  · exact ((ray_continuous hf hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs y hy
    exact hM _ (ball_subset_closedBall (smul_mem hy (Ioc_subset_Icc_self hs)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs y hy
    exact hder y hy s hs

theorem radial_differentiableOn (hf : DifferentiableOn ℂ f (ball 0 ρ)) :
    DifferentiableOn ℂ (radial f) (ball 0 ρ) := fun _ hx =>
  (radial_hasFDerivAt hf hx).differentiableAt.differentiableWithinAt

theorem radial_apply (hf : DifferentiableOn ℂ f (ball 0 ρ)) (hx : x ∈ ball (0 : E) ρ) (v : E) :
    fderiv ℂ (radial f) x v = ∫ s in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • x) v := by
  rw [(radial_hasFDerivAt hf hx).fderiv]
  exact ContinuousLinearMap.intervalIntegral_apply
    ((ray_continuous hf hx).intervalIntegrable_of_Icc zero_le_one) v

/-- Directional derivatives do not increase. -/
theorem radial_bound (hf : DifferentiableOn ℂ f (ball 0 ρ)) {v : E} {ε : ℝ}
    (h : ∀ y ∈ ball (0 : E) ρ, ‖fderiv ℂ f y v‖ ≤ ε) (hx : x ∈ ball (0 : E) ρ) :
    ‖fderiv ℂ (radial f) x v‖ ≤ ε := by
  rw [radial_apply hf hx]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => fderiv ℂ f ((s : ℂ) • x) v) (C := ε) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      exact h _ (smul_mem hx (Ioc_subset_Icc_self hs))
  simpa using this

/-- Euler's equation. -/
theorem radial_euler (hf : DifferentiableOn ℂ f (ball 0 ρ)) (hx : x ∈ ball (0 : E) ρ) :
    fderiv ℂ (radial f) x x = f x - f 0 := by
  rw [radial_apply hf hx]
  have h : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f ((s : ℂ) • x))
      (fderiv ℂ f ((s : ℂ) • x) x) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have h₁ : HasDerivAt (fun s : ℝ => (s : ℂ) • x) x s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).smul_const x
    exact ((hf.differentiableAt (isOpen_ball.mem_nhds (smul_mem hx hs))).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt s h₁
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (((ray_continuous hf hx).clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one)]
  simp

/-! ## Logarithms -/

/-- The logarithmic derivative in the radial direction. -/
def radialLog (G : E → ℂ) : E → ℂ := radial fun y => fderiv ℂ G y y / G y

section Log

variable {G : E → ℂ}

theorem logDeriv_differentiableOn (hG : DifferentiableOn ℂ G (ball 0 ρ))
    (h₀ : ∀ y ∈ ball (0 : E) ρ, G y ≠ 0) :
    DifferentiableOn ℂ (fun y => fderiv ℂ G y y / G y) (ball 0 ρ) := by
  simp only [div_eq_mul_inv]
  exact ((fderiv_differentiableOn isOpen_ball hG).clm_apply differentiableOn_id).mul
    (hG.fun_inv h₀)

theorem radialLog_differentiableOn (hG : DifferentiableOn ℂ G (ball 0 ρ))
    (h₀ : ∀ y ∈ ball (0 : E) ρ, G y ≠ 0) : DifferentiableOn ℂ (radialLog G) (ball 0 ρ) :=
  radial_differentiableOn (logDeriv_differentiableOn hG h₀)

/-- The function is the exponential of its radial logarithm. -/
theorem exp_radialLog (hG : DifferentiableOn ℂ G (ball 0 ρ))
    (h₀ : ∀ y ∈ ball (0 : E) ρ, G y ≠ 0) (hx : x ∈ ball (0 : E) ρ) :
    G x = G 0 * Complex.exp (radialLog G x) := by
  have hg : DifferentiableOn ℂ (fun y => fderiv ℂ G y y / G y) (ball 0 ρ) :=
    logDeriv_differentiableOn hG h₀
  have hL := radialLog_differentiableOn hG h₀
  let u : ℝ → ℂ := fun s => G ((s : ℂ) • x) * Complex.exp (-radialLog G ((s : ℂ) • x))
  have hray : ContinuousOn (fun s : ℝ => (s : ℂ) • x) (Icc 0 1) := by fun_prop
  have hc : ContinuousOn u (Icc 0 1) :=
    (hG.continuousOn.comp hray fun s hs => smul_mem hx hs).mul
      (Complex.continuous_exp.comp_continuousOn
        (hL.continuousOn.comp hray fun s hs => smul_mem hx hs).neg)
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u 0 s := by
    intro s hs
    have hm := smul_mem hx (Ioo_subset_Icc_self hs)
    have h₁ : HasDerivAt (fun s : ℝ => (s : ℂ) • x) x s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).smul_const x
    have h₂ := ((hG.differentiableAt (isOpen_ball.mem_nhds hm)).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt s h₁
    have h₃ := ((hL.differentiableAt (isOpen_ball.mem_nhds hm)).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt s h₁
    have h₄ := h₂.mul h₃.neg.cexp
    refine h₄.congr_deriv ?_
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
    have e := radial_euler hg hm
    simp only [map_zero, zero_div, sub_zero, map_smul, smul_eq_mul] at e
    have e' : fderiv ℂ (radialLog G) ((s : ℂ) • x) x =
        fderiv ℂ G ((s : ℂ) • x) x / G ((s : ℂ) • x) := by
      apply mul_left_cancel₀ hs'
      rw [← mul_div_assoc]
      exact e
    simp only [Function.comp_apply, Pi.neg_apply, ContinuousLinearMap.coe_restrictScalars']
    rw [e']
    have hGm : G ((s : ℂ) • x) ≠ 0 := h₀ _ hm
    have e₃ : G ((s : ℂ) • x) * (fderiv ℂ G ((s : ℂ) • x) x / G ((s : ℂ) • x)) =
        fderiv ℂ G ((s : ℂ) • x) x := mul_div_cancel₀ _ hGm
    linear_combination (-Complex.exp (-radialLog G ((s : ℂ) • x))) * e₃
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
    intervalIntegrable_const
  have hz : radialLog G 0 = 0 := by simp [radialLog, radial]
  simp only [intervalIntegral.integral_zero, u, Complex.ofReal_one, one_smul, Complex.ofReal_zero,
    zero_smul, hz, neg_zero, Complex.exp_zero, mul_one] at hi
  have h₁ := (sub_eq_zero.mp hi.symm)
  rw [← h₁, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- The derivative of the logarithm. -/
theorem fderiv_radialLog (hG : DifferentiableOn ℂ G (ball 0 ρ))
    (h₀ : ∀ y ∈ ball (0 : E) ρ, G y ≠ 0) (hx : x ∈ ball (0 : E) ρ) (v : E) :
    fderiv ℂ (radialLog G) x v = fderiv ℂ G x v / G x := by
  have hnh := isOpen_ball.mem_nhds hx
  have hL := ((radialLog_differentiableOn hG h₀).differentiableAt hnh).hasFDerivAt
  have h₁ : HasFDerivAt G ((G 0 * Complex.exp (radialLog G x)) • fderiv ℂ (radialLog G) x) x := by
    have h := (hL.cexp.const_mul (G 0)).congr_of_eventuallyEq
      (f₁ := G) (by filter_upwards [hnh] with y hy using exp_radialLog hG h₀ hy)
    rwa [smul_smul] at h
  rw [h₁.fderiv, ← exp_radialLog hG h₀ hx]
  simp [h₀ x hx]

end Log

/-! ## Determinants -/

section Det

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Op (ι : Type*) := (ι → ℂ) →L[ℂ] (ι → ℂ)

/-- The determinant of `1 + A`. -/
def detOne (A : Op ι) : ℂ := (ContinuousLinearMap.id ℂ (ι → ℂ) + A).det

theorem detOne_matrix (A : Op ι) : detOne A =
    (1 + LinearMap.toMatrix' (A : (ι → ℂ) →ₗ[ℂ] ι → ℂ)).det := by
  rw [detOne, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1
  ext i j
  simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]

theorem detOne_differentiable : Differentiable ℂ (detOne (ι := ι)) := by
  have h : (detOne (ι := ι)) = fun A => ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
      ∏ i, ((1 : Matrix ι ι ℂ) (σ i) i + A (Pi.single i 1) (σ i)) := by
    funext A
    rw [detOne_matrix, Matrix.det_apply]
    simp [LinearMap.toMatrix'_apply]
  rw [h]
  have hA : ∀ i j : ι, Differentiable ℂ fun A : Op ι => A (Pi.single i 1) j := fun i j =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).comp
      (ContinuousLinearMap.apply ℂ (ι → ℂ) (Pi.single i 1))).differentiable
  fun_prop

theorem detOne_zero : detOne (0 : Op ι) = 1 := by
  rw [detOne, add_zero]
  exact LinearMap.det_id

/-- The inverse of `1 + A` for `‖A‖ < 1`. -/
theorem exists_inverse {A : Op ι} (hA : ‖A‖ < 1) : ∃ T : Op ι,
    (ContinuousLinearMap.id ℂ (ι → ℂ) + A).comp T = ContinuousLinearMap.id ℂ _ ∧
      ∀ v, (1 - ‖A‖) * ‖T v‖ ≤ ‖v‖ := by
  let u := Units.oneSub (-A) (by rwa [norm_neg])
  have hu : (u : Op ι) = ContinuousLinearMap.id ℂ (ι → ℂ) + A := by
    simp [u, ContinuousLinearMap.one_def]
  have h : (ContinuousLinearMap.id ℂ (ι → ℂ) + A).comp (↑u⁻¹ : Op ι) =
      ContinuousLinearMap.id ℂ _ := by
    rw [← hu]
    exact u.mul_inv
  refine ⟨↑u⁻¹, h, fun v => ?_⟩
  have h₁ : (↑u⁻¹ : Op ι) v + A ((↑u⁻¹ : Op ι) v) = v := by
    have := congrArg (fun B : Op ι => B v) h
    simpa using this
  have h₂ : ‖(↑u⁻¹ : Op ι) v‖ ≤ ‖v‖ + ‖A‖ * ‖(↑u⁻¹ : Op ι) v‖ := by
    calc ‖(↑u⁻¹ : Op ι) v‖ = ‖v - A ((↑u⁻¹ : Op ι) v)‖ :=
          congrArg norm (eq_sub_of_add_eq h₁)
      _ ≤ ‖v‖ + ‖A ((↑u⁻¹ : Op ι) v)‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact A.le_opNorm _
  linarith

theorem clm_det_comp (A B : Op ι) : (A.comp B).det = A.det * B.det := LinearMap.det_comp _ _

theorem detOne_ne_zero {A : Op ι} (hA : ‖A‖ < 1) : detOne A ≠ 0 := by
  obtain ⟨T, hT, -⟩ := exists_inverse hA
  intro h
  have := congrArg ContinuousLinearMap.det hT
  rw [clm_det_comp, show (ContinuousLinearMap.id ℂ (ι → ℂ) + A).det = detOne A from rfl,
    h, zero_mul] at this
  exact zero_ne_one (this.trans LinearMap.det_id)

theorem det_line (M : Matrix ι ι ℂ) :
    HasDerivAt (fun s : ℂ => (1 + s • M).det) M.trace 0 := by
  have h := (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) •
    M.map Polynomial.C)).hasDerivAt 0
  rw [Matrix.derivative_det_one_add_X_smul] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  have := RingHom.map_det (Polynomial.evalRingHom s)
    (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)
  simp only [Polynomial.coe_evalRingHom] at this
  change (1 + s • M).det = Polynomial.eval s _
  rw [this]
  congr 1
  ext i j
  by_cases hij : i = j
  · simp [hij]; exact mul_comm _ _
  · simp [hij]; exact mul_comm _ _

/-- Jacobi's formula. -/
theorem fderiv_detOne {A T : Op ι}
    (hT : (ContinuousLinearMap.id ℂ (ι → ℂ) + A).comp T = ContinuousLinearMap.id ℂ _) (X : Op ι) :
    fderiv ℂ detOne A X = detOne A *
      LinearMap.trace ℂ (ι → ℂ) (T.comp X : (ι → ℂ) →ₗ[ℂ] ι → ℂ) := by
  have h₁ : HasDerivAt (fun s : ℂ => detOne (A + s • X)) (fderiv ℂ detOne A X) 0 := by
    have hl : HasDerivAt (fun s : ℂ => A + s • X) X 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const X).const_add A
    have hd : HasFDerivAt detOne (fderiv ℂ detOne A) (A + (0 : ℂ) • X) := by
      rw [show A + (0 : ℂ) • X = A by ext v; simp]
      exact (detOne_differentiable (ι := ι) A).hasFDerivAt
    have := hd.comp_hasDerivAt (0 : ℂ) hl
    exact this
  have h₂ : (fun s : ℂ => detOne (A + s • X)) = fun s => detOne A *
      (1 + s • LinearMap.toMatrix' (T.comp X : (ι → ℂ) →ₗ[ℂ] ι → ℂ)).det := by
    funext s
    have : ContinuousLinearMap.id ℂ (ι → ℂ) + (A + s • X) =
        (ContinuousLinearMap.id ℂ (ι → ℂ) + A).comp
          (ContinuousLinearMap.id ℂ (ι → ℂ) + s • T.comp X) := by
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_smul,
        ← ContinuousLinearMap.comp_assoc, hT, ContinuousLinearMap.id_comp, add_assoc]
    have hs := detOne_matrix (s • T.comp X)
    rw [detOne, this, clm_det_comp]
    change detOne A * detOne (s • T.comp X) = _
    rw [hs]
    simp
  have h₃ := (det_line (LinearMap.toMatrix' (T.comp X : (ι → ℂ) →ₗ[ℂ] ι → ℂ))).const_mul (detOne A)
  rw [← h₂] at h₃
  rw [h₁.unique h₃, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
  rfl

end Det

end

end DesignCount
