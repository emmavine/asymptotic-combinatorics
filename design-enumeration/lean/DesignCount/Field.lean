module

public import DesignCount.Deformation
public import DesignCount.Retract
public import DesignCount.NormalForm
public import DesignCount.Fourier

@[expose] public section

/-!
# The deformed integral

Let `T` be a holomorphic map on a ball of `ℂ^ι` and let `χ` be a periodic cutoff. The torus is moved
by the field `z T(χ(θ)/z) - χ(θ)`, where `χ` acts on each coordinate. For an entire periodic
function the integral over the torus becomes the integral of `moved`, which contains the
Jacobian (`integral_moved`).
-/

namespace DesignCount

open MeasureTheory Set Filter Topology Metric

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The period lattice -/

/-- The basis of the lattice `2 π ℤ^ι`. -/
def lattice (ι : Type*) [Fintype ι] [DecidableEq ι] : Module.Basis ι ℝ (ι → ℝ) :=
  (Pi.basisFun ℝ ι).isUnitSMul (w := fun _ => 2 * Real.pi)
    fun _ => (isUnit_iff_ne_zero.mpr (by positivity))

theorem lattice_repr (x : ι → ℝ) (a : ι) : (lattice ι).repr x a = (2 * Real.pi)⁻¹ * x a := by
  rw [lattice, Module.Basis.repr_isUnitSMul]
  simp [Units.smul_def]

theorem domain_eq : ZSpan.fundamentalDomain (lattice ι) = period ι := by
  ext x
  rw [ZSpan.mem_fundamentalDomain, period, Set.mem_univ_pi]
  refine forall_congr' fun a => ?_
  have hp := Real.two_pi_pos
  rw [lattice_repr, mem_Ico, mem_Ico]
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [inv_mul_lt_iff₀ hp, mul_one] at h₂
    exact ⟨by rwa [mul_nonneg_iff_of_pos_left (by positivity)] at h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by positivity, by rwa [inv_mul_lt_iff₀ hp, mul_one]⟩

theorem mem_lattice {l : ι → ℝ} (h : l ∈ Submodule.span ℤ (range (lattice ι))) :
    ∃ k : ι → ℤ, ∀ a, l a = k a * (2 * Real.pi) := by
  have h₁ := ((lattice ι).mem_span_iff_repr_mem ℤ l).mp h
  choose k hk using h₁
  refine ⟨k, fun a => ?_⟩
  have h₂ := hk a
  rw [lattice_repr, eq_inv_mul_iff_mul_eq₀ (by positivity)] at h₂
  rw [← h₂, mul_comm]
  simp

/-! ## The field -/

variable (T : (ι → ℂ) → ι → ℂ) (χ : ℝ → ℝ) (z : ℝ)

/-- The point of the ball attached to `θ`. -/
def inner (θ : ι → ℝ) : ι → ℂ := fun a => ((z⁻¹ * χ (θ a) : ℝ) : ℂ)

/-- The displacement. -/
def field (θ : ι → ℝ) : ι → ℂ := fun a => z * T (inner χ z θ) a - χ (θ a)

/-- The matrix of the derivative of `T - id`. -/
def excess (x : ι → ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => (fderiv ℂ T x (unit j) - unit j) i

/-- The new integrand. -/
def moved (I : (ι → ℂ) → ℂ) (θ : ι → ℝ) : ℂ :=
  (1 + excess T (inner χ z θ) * Matrix.diagonal fun j => ((deriv χ (θ j) : ℝ) : ℂ)).det *
    I (fun a => θ a + field T χ z θ a)

variable {T χ z} {ρ r C : ℝ}

theorem inner_norm (hz : 0 < z) (hr : 0 ≤ r) (hχ : ∀ x, |χ x| ≤ r) (θ : ι → ℝ) :
    ‖inner χ z θ‖ ≤ z⁻¹ * r := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  rw [inner, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hz)]
  exact mul_le_mul_of_nonneg_left (hχ _) (by positivity)

theorem det_excess (x : ι → ℂ) : (1 + excess T x).det = (fderiv ℂ T x).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1
  ext i j
  simp [excess, LinearMap.toMatrix'_apply, unit, Matrix.one_apply, Pi.single_apply]

/-- The linear map `v ↦ (χ'(θ_a) v_a)_a`, into complex vectors. -/
def scaleMap (D : ι → ℝ) : (ι → ℝ) →L[ℝ] ι → ℂ :=
  ContinuousLinearMap.pi fun a =>
    Complex.ofRealCLM.comp (D a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a)

theorem scaleMap_apply (D : ι → ℝ) (v : ι → ℝ) (a : ι) :
    scaleMap D v a = ((D a * v a : ℝ) : ℂ) := by simp [scaleMap]

theorem scaled_hasFDerivAt (c : ℝ) (hχ : ContDiff ℝ 1 χ) (θ : ι → ℝ) :
    HasFDerivAt (fun θ : ι → ℝ => fun a => ((c * χ (θ a) : ℝ) : ℂ))
      (c • scaleMap fun a => deriv χ (θ a)) θ := by
  rw [hasFDerivAt_pi']
  intro a
  have h₁ : HasDerivAt (fun x => c * χ x) (c * deriv χ (θ a)) (θ a) :=
    ((hχ.differentiable one_ne_zero (θ a)).hasDerivAt).const_mul c
  have h₂ := h₁.comp_hasFDerivAt θ ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : ι => ℝ) a).hasFDerivAt (x := θ))
  refine (Complex.ofRealCLM.hasFDerivAt.comp θ h₂).congr_fderiv ?_
  ext v
  simp [scaleMap_apply, mul_assoc]

theorem field_hasFDerivAt (hz : z ≠ 0) (hχ : ContDiff ℝ 1 χ) (hT : DifferentiableOn ℂ T (ball 0 ρ))
    {θ : ι → ℝ} (hθ : inner χ z θ ∈ ball (0 : ι → ℂ) ρ) :
    HasFDerivAt (field T χ z)
      (((fderiv ℂ T (inner χ z θ)).restrictScalars ℝ).comp (scaleMap fun a => deriv χ (θ a)) -
        scaleMap fun a => deriv χ (θ a)) θ := by
  have h₁ := scaled_hasFDerivAt (ι := ι) z⁻¹ hχ θ
  have h₂ := ((hT.differentiableAt (isOpen_ball.mem_nhds hθ)).hasFDerivAt.restrictScalars ℝ).comp
    θ h₁
  have h₃ := (h₂.const_smul z).sub (scaled_hasFDerivAt (ι := ι) 1 hχ θ)
  refine (h₃.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
  · rw [one_smul, ContinuousLinearMap.comp_smul, smul_smul, mul_inv_cancel₀ hz, one_smul]
  · funext a
    simp [field, inner]

theorem field_contDiff (hχ : ContDiff ℝ 1 χ) (hT : DifferentiableOn ℂ T (ball 0 ρ))
    (hθ : ∀ θ : ι → ℝ, inner χ z θ ∈ ball (0 : ι → ℂ) ρ) : ContDiff ℝ 1 (field T χ z) := by
  have hT' : ContDiffOn ℝ 1 T (ball 0 ρ) := by
    have : ContDiffOn ℂ 1 T (ball 0 ρ) :=
      (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).mpr
        ⟨hT, by simp, contDiffOn_zero.mpr (fderiv_differentiableOn isOpen_ball hT).continuousOn⟩
    exact this.restrict_scalars ℝ
  have hin : ContDiff ℝ 1 (inner (ι := ι) χ z) := by
    refine contDiff_pi.mpr fun a => Complex.ofRealCLM.contDiff.comp ?_
    exact contDiff_const.mul (hχ.comp (by fun_prop))
  have hc : ContDiff ℝ 1 fun θ : ι → ℝ => T (inner χ z θ) :=
    contDiff_iff_contDiffAt.mpr fun θ =>
      (hT'.contDiffAt (isOpen_ball.mem_nhds (hθ θ))).comp θ hin.contDiffAt
  refine contDiff_pi.mpr fun a => ?_
  refine ContDiff.sub (contDiff_const.mul (contDiff_pi.mp hc a)) ?_
  exact Complex.ofRealCLM.contDiff.comp (hχ.comp (by fun_prop))

/-- **The integral on the moved torus.** -/
theorem integral_moved {I : (ι → ℂ) → ℂ} (hI : Differentiable ℂ I)
    (hIp : ∀ (k : ι → ℤ) z, I (fun a => z a + (k a * (2 * Real.pi) : ℝ)) = I z)
    (hz : 0 < z) (hr : 0 ≤ r) (hχ : ContDiff ℝ 1 χ) (hχr : ∀ x, |χ x| ≤ r) (hrρ : z⁻¹ * r < ρ)
    (hχp : ∀ x (m : ℤ), χ (x + m * (2 * Real.pi)) = χ x) (hC : 0 ≤ C) (hχd : ∀ x, |deriv χ x| ≤ C)
    (hT : DifferentiableOn ℂ T (ball 0 ρ)) :
    ∫ x in period ι, moved T χ z I x = ∫ x in period ι, I fun a => x a := by
  have hin : ∀ θ : ι → ℝ, inner χ z θ ∈ ball (0 : ι → ℂ) ρ := fun θ =>
    mem_ball_zero_iff.mpr ((inner_norm hz hr hχr θ).trans_lt hrρ)
  have hG := field_contDiff (z := z) hχ hT hin
  have hG' := fun θ => field_hasFDerivAt hz.ne' hχ hT (hin θ)
  let V₁ : (ι → ℝ) → ι → ℝ := fun θ a => (field T χ z θ a).re
  let V₂ : (ι → ℝ) → ι → ℝ := fun θ a => (field T χ z θ a).im
  have c₁ : ContDiff ℝ 1 V₁ := contDiff_pi.mpr fun a =>
    Complex.reCLM.contDiff.comp (contDiff_pi.mp hG a)
  have c₂ : ContDiff ℝ 1 V₂ := contDiff_pi.mpr fun a =>
    Complex.imCLM.contDiff.comp (contDiff_pi.mp hG a)
  have hd₁ : ∀ θ v a, fderiv ℝ V₁ θ v a = (fderiv ℝ (field T χ z) θ v a).re := by
    intro θ v a
    have h₁ : HasFDerivAt V₁ (ContinuousLinearMap.pi fun a => Complex.reCLM.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) a).comp
          (fderiv ℝ (field T χ z) θ))) θ := by
      refine hasFDerivAt_pi.mpr fun a => ?_
      exact Complex.reCLM.hasFDerivAt.comp θ
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) a).hasFDerivAt.comp θ
          ((hG.differentiable one_ne_zero θ).hasFDerivAt))
    rw [h₁.fderiv]; rfl
  have hd₂ : ∀ θ v a, fderiv ℝ V₂ θ v a = (fderiv ℝ (field T χ z) θ v a).im := by
    intro θ v a
    have h₁ : HasFDerivAt V₂ (ContinuousLinearMap.pi fun a => Complex.imCLM.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) a).comp
          (fderiv ℝ (field T χ z) θ))) θ := by
      refine hasFDerivAt_pi.mpr fun a => ?_
      exact Complex.imCLM.hasFDerivAt.comp θ
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) a).hasFDerivAt.comp θ
          ((hG.differentiable one_ne_zero θ).hasFDerivAt))
    rw [h₁.fderiv]; rfl
  -- a uniform bound for the derivative
  have : ProperSpace (ι → ℂ) := FiniteDimensional.proper ℂ _
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ι → ℂ) (z⁻¹ * r)).exists_bound_of_continuousOn
    ((fderiv_differentiableOn isOpen_ball hT).continuousOn.mono (closedBall_subset_ball hrρ))
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (mem_closedBall_self (by positivity)))
  have hsc : ∀ (θ v : ι → ℝ), ‖scaleMap (fun a => deriv χ (θ a)) v‖ ≤ C * ‖v‖ := by
    intro θ v
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [scaleMap_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hχd _) (norm_le_pi_norm v a) (abs_nonneg _) hC
  have hbd : ∀ θ v, ‖fderiv ℝ (field T χ z) θ v‖ ≤ (A + 1) * C * ‖v‖ := by
    intro θ v
    rw [(hG' θ).fderiv]
    have h₁ := hsc θ v
    have h₂ := ((fderiv ℂ T (inner χ z θ)).le_opNorm (scaleMap (fun a => deriv χ (θ a)) v)).trans
      (mul_le_mul (hA _ (mem_closedBall_zero_iff.mpr (inner_norm hz hr hχr θ))) h₁
        (norm_nonneg _) hA0)
    calc _ ≤ ‖fderiv ℂ T (inner χ z θ) (scaleMap (fun a => deriv χ (θ a)) v)‖ +
          ‖scaleMap (fun a => deriv χ (θ a)) v‖ := norm_sub_le _ _
      _ ≤ A * (C * ‖v‖) + C * ‖v‖ := add_le_add h₂ h₁
      _ = _ := by ring
  have b₁ : ∀ θ, ‖fderiv ℝ V₁ θ‖ ≤ (A + 1) * C := fun θ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [hd₁]
    exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ a).trans (hbd θ v))
  have b₂ : ∀ θ, ‖fderiv ℝ V₂ θ‖ ≤ (A + 1) * C := fun θ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [hd₂]
    exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ a).trans (hbd θ v))
  have hper : ∀ l ∈ Submodule.span ℤ (range (lattice ι)), ∀ x,
      field T χ z (l + x) = field T χ z x := by
    intro l hl x
    obtain ⟨k, hk⟩ := mem_lattice hl
    have : ∀ a, χ ((l + x) a) = χ (x a) := fun a => by
      rw [Pi.add_apply, hk a, add_comm]; exact hχp _ _
    have hi : inner χ z (l + x) = inner χ z x := by
      funext a; simp only [inner, this]
    funext a
    simp only [field, hi, this]
  have key := torus_deformation (lattice ι) hI (fun l hl w => by
      obtain ⟨k, hk⟩ := mem_lattice hl
      rw [← hIp k w]
      congr 1
      funext a
      simp only [Pi.add_apply, up, hk a]
      exact add_comm _ _) c₁ c₂
    (fun l hl x => by simp only [V₁, hper l hl x]) (fun l hl x => by simp only [V₂, hper l hl x])
    b₁ b₂
  rw [domain_eq] at key
  refine Eq.trans ?_ key
  refine setIntegral_congr_fun ?_ fun θ _ => ?_
  · exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [moved]
  have hm : 1 + jacobian V₁ θ + Complex.I • jacobian V₂ θ =
      1 + excess T (inner χ z θ) * Matrix.diagonal fun j => ((deriv χ (θ j) : ℝ) : ℂ) := by
    ext i j
    rw [add_assoc, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
    congr 1
    rw [Matrix.smul_apply, jacobian_apply, jacobian_apply, hd₁, hd₂, Matrix.mul_diagonal,
      smul_eq_mul, mul_comm Complex.I, Complex.re_add_im, (hG' θ).fderiv]
    have hs : scaleMap (fun a => deriv χ (θ a)) (Pi.single j 1) =
        ((deriv χ (θ j) : ℝ) : ℂ) • (unit j : ι → ℂ) := by
      funext a
      rw [scaleMap_apply, Pi.smul_apply, smul_eq_mul, unit]
      by_cases h : a = j
      · subst h; simp
      · simp [h]
    change (fderiv ℂ T (inner χ z θ) (scaleMap (fun a => deriv χ (θ a)) (Pi.single j 1)) -
      scaleMap (fun a => deriv χ (θ a)) (Pi.single j 1)) i = _
    rw [hs, map_smul, ← smul_sub, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [hm]
  congr 2
  funext a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, up, V₁, V₂]
  rw [add_assoc, mul_comm Complex.I, Complex.re_add_im]

/-- The new integrand is continuous. -/
theorem moved_continuous {I : (ι → ℂ) → ℂ} (hI : Differentiable ℂ I) (hz : 0 < z) (hr : 0 ≤ r)
    (hχ : ContDiff ℝ 1 χ) (hχr : ∀ x, |χ x| ≤ r) (hrρ : z⁻¹ * r < ρ)
    (hT : DifferentiableOn ℂ T (ball 0 ρ)) : Continuous (moved T χ z I) := by
  have hin : ∀ θ : ι → ℝ, inner χ z θ ∈ ball (0 : ι → ℂ) ρ := fun θ =>
    mem_ball_zero_iff.mpr ((inner_norm hz hr hχr θ).trans_lt hrρ)
  have hc := hχ.continuous
  have hcin : Continuous (inner (ι := ι) χ z) := by unfold inner; fun_prop
  have hd := hχ.continuous_deriv le_rfl
  have hT' : Continuous fun θ : ι → ℝ => fderiv ℂ T (inner χ z θ) :=
    (fderiv_differentiableOn isOpen_ball hT).continuousOn.comp_continuous hcin hin
  have hf := (field_contDiff (z := z) hχ hT hin).continuous
  unfold moved
  refine Continuous.mul (Continuous.matrix_det ?_) (hI.continuous.comp ?_)
  · refine continuous_const.add (Continuous.matrix_mul ?_ ?_)
    · refine continuous_matrix fun i j => ?_
      simp only [excess, Matrix.of_apply, Pi.sub_apply]
      exact ((continuous_apply i).comp (hT'.clm_apply continuous_const)).sub continuous_const
    · refine Continuous.matrix_diagonal (continuous_pi fun j => ?_)
      exact Complex.continuous_ofReal.comp (hd.comp (continuous_apply j))
  · exact continuous_pi fun a => (Complex.continuous_ofReal.comp (continuous_apply a)).add
      ((continuous_apply a).comp hf)

end

end DesignCount
