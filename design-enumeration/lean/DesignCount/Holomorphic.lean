module

public import Mathlib

@[expose] public section

/-!
# Holomorphic functions of several variables

Everything is stated for maps which are complex differentiable on an open set of a finite
dimensional space. The derivative is again differentiable, its size is controlled by
the size of the map, and second derivatives are symmetric.
-/

namespace DesignCount

open Metric Set Filter Topology MeasureTheory

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Cauchy's estimate for the derivative. -/
theorem cauchy_bound {f : E → F} {x : E} {δ M : ℝ} (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f (ball x δ)) (hM : ∀ y ∈ ball x δ, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ 2 * M / δ := by
  refine Complex.norm_fderiv_le_div_of_mapsTo_ball hf (fun y hy => ?_) hδ
  rw [mem_closedBall, dist_eq_norm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hM y hy) (hM x (mem_ball_self hδ)))

theorem ball_sub {x : E} {ρ δ : ℝ} (hx : x ∈ ball (0 : E) (ρ - δ)) :
    ball x δ ⊆ ball 0 ρ := by
  intro y hy
  rw [mem_ball_zero_iff] at hx ⊢
  rw [mem_ball, dist_eq_norm] at hy
  calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    _ < ρ := by linarith

section Finite

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- Each directional derivative is differentiable, by Cauchy's formula on a circle. -/
theorem directional_differentiableAt {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {x₀ : E} (hx₀ : x₀ ∈ U) (v : E) :
    DifferentiableAt ℂ (fun x => fderiv ℂ f x v) x₀ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  have : ProperSpace (E →L[ℂ] F) := FiniteDimensional.proper ℂ (E →L[ℂ] F)
  borelize E
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r := R / 4
  have hr : 0 < r := by positivity
  let s := r / (‖v‖ + 1)
  have hv1 : 0 < ‖v‖ + 1 := by positivity
  have hs : 0 < s := by positivity
  have hsv : s * ‖v‖ ≤ r := by
    have : s * (‖v‖ + 1) = r := div_mul_cancel₀ _ hv1.ne'
    nlinarith
  have hsub : closedBall x₀ (3 * r) ⊆ U := (closedBall_subset_ball (by simp only [r]; linarith)).trans hRU
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (3 * r)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  have hmove : ∀ x ∈ ball x₀ r, ∀ z : ℂ, ‖z‖ ≤ s → x + z • v ∈ ball x₀ (2 * r + r / 2) := by
    intro x hx z hz
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have h₁ : ‖z • v‖ ≤ r := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans hsv
    calc ‖x + z • v - x₀‖ = ‖(x - x₀) + z • v‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖z • v‖ := norm_add_le _ _
      _ < _ := by linarith
  have hin : ∀ y ∈ ball x₀ (2 * r + r / 2), y ∈ U := fun y hy =>
    hsub (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hy)
  have hder : ∀ y ∈ ball x₀ (2 * r + r / 2), HasFDerivAt f (fderiv ℂ f y) y := fun y hy =>
    (hf.differentiableAt (hU.mem_nhds (hin y hy))).hasFDerivAt
  have hbd : ∀ y ∈ ball x₀ (2 * r + r / 2), ‖fderiv ℂ f y‖ ≤ 2 * M / (r / 2) := by
    intro y hy
    have hb : ball y (r / 2) ⊆ closedBall x₀ (3 * r) := by
      intro z hz
      rw [mem_ball] at hz hy
      rw [mem_closedBall]
      linarith [dist_triangle z y x₀]
    exact cauchy_bound (by positivity) (hf.mono (hb.trans hsub)) fun z hz => hM z (hb hz)
  let c : ℝ → ℂ := fun θ => deriv (circleMap 0 s) θ * (1 / (circleMap 0 s θ - 0) ^ 2)
  have hcirc : ∀ θ, ‖circleMap 0 s θ‖ = s := fun θ => by simp [abs_of_pos hs]
  have hne : ∀ θ, circleMap 0 s θ - 0 ≠ 0 := fun θ h => by
    rw [sub_zero] at h
    have := hcirc θ
    rw [h, norm_zero] at this
    exact hs.ne this
  have hcc : Continuous c := by
    have h₁ : Continuous (deriv (circleMap 0 s)) := by
      simp only [funext (deriv_circleMap 0 s)]
      fun_prop
    exact h₁.mul (continuous_const.div (((continuous_circleMap 0 s).sub continuous_const).pow 2)
      fun θ => pow_ne_zero 2 (hne θ))
  have hcauchy : ∀ x ∈ ball x₀ r, fderiv ℂ f x v =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi,
        c θ • f (x + circleMap 0 s θ • v) := by
    intro x hx
    have hline : ∀ z ∈ closedBall (0 : ℂ) s, HasDerivAt (fun z : ℂ => f (x + z • v))
        (fderiv ℂ f (x + z • v) v) z := by
      intro z hz
      have h₁ : HasDerivAt (fun z : ℂ => x + z • v) v z := by
        simpa using ((hasDerivAt_id z).smul_const v).const_add x
      exact (hder _ (hmove x hx z (by simpa using hz))).comp_hasDerivAt z h₁
    have hd : DiffContOnCl ℂ (fun z : ℂ => f (x + z • v)) (ball 0 s) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hs.ne']
      exact fun z hz => (hline z hz).differentiableAt.differentiableWithinAt
    have h₀ := (hline 0 (mem_closedBall_self hs.le)).deriv
    rw [zero_smul, add_zero] at h₀
    have h₁ := hd.deriv_eq_smul_circleIntegral hs
    rw [← h₀, eq_inv_smul_iff₀ Complex.two_pi_I_ne_zero, ← h₁, circleIntegral]
    simp only [c, smul_smul]
  have hpar : HasFDerivAt (fun x => ∫ θ in (0 : ℝ)..2 * Real.pi,
      c θ • f (x + circleMap 0 s θ • v))
      (∫ θ in (0 : ℝ)..2 * Real.pi, c θ • fderiv ℂ f (x₀ + circleMap 0 s θ • v)) x₀ := by
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hcts : ∀ x ∈ ball x₀ r, Continuous fun θ => c θ • f (x + circleMap 0 s θ • v) := by
      intro x hx
      refine hcc.smul (continuous_iff_continuousAt.mpr fun θ => ?_)
      have h₁ : ContinuousAt f (x + circleMap 0 s θ • v) :=
        (hder _ (hmove x hx _ (hcirc θ).le)).continuousAt
      exact ContinuousAt.comp (f := fun θ => x + circleMap 0 s θ • v) h₁ (by fun_prop)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      hcc.continuousOn
    have hm : Measurable fun θ => fderiv ℂ f (x₀ + circleMap 0 s θ • v) := by
      refine (measurable_fderiv ℂ f).comp (Continuous.measurable ?_)
      fun_prop
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x θ => c θ • f (x + circleMap 0 s θ • v))
      (F' := fun x θ => c θ • fderiv ℂ f (x + circleMap 0 s θ • v))
      (bound := fun _ => C * (2 * M / (r / 2)))
      (ball_mem_nhds x₀ hr) ?_ ?_ ?_ ?_ (integrable_const _) ?_
    · filter_upwards [ball_mem_nhds x₀ hr] with x hx
      exact (hcts x hx).aestronglyMeasurable
    · exact ((hcts x₀ (mem_ball_self hr)).continuousOn.integrableOn_compact
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).mono_set Ioc_subset_Icc_self
    · exact hcc.aestronglyMeasurable.smul hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ x hx
      rw [norm_smul]
      have h₁ := hC θ (Ioc_subset_Icc_self hθ)
      exact mul_le_mul h₁ (hbd _ (hmove x hx _ (hcirc θ).le)) (norm_nonneg _)
        ((norm_nonneg _).trans h₁)
    · refine Eventually.of_forall fun θ x hx => ?_
      have h₁ : HasFDerivAt (fun x : E => x + circleMap 0 s θ • v)
          (ContinuousLinearMap.id ℂ E) x := (hasFDerivAt_id x).add_const _
      have h₂ := (hder _ (hmove x hx _ (hcirc θ).le)).comp x h₁
      rw [ContinuousLinearMap.comp_id] at h₂
      exact h₂.const_smul (c θ)
  have hfin := (hpar.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt
  refine hfin.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x₀ hr] with x hx
  exact hcauchy x hx

/-- The derivative of a holomorphic map is holomorphic. -/
theorem fderiv_differentiableOn {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (fderiv ℂ f) U := by
  intro x hx
  let b := Module.finBasis ℂ E
  have h : fderiv ℂ f = fun x => ∑ i, ContinuousLinearMap.smulRightL ℂ E F
      (LinearMap.toContinuousLinearMap (b.coord i)) (fderiv ℂ f x (b i)) := by
    funext y
    ext v
    rw [ContinuousLinearMap.sum_apply]
    conv_lhs => rw [← b.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [h]
  refine (DifferentiableAt.fun_sum fun i _ => ?_).differentiableWithinAt
  exact (ContinuousLinearMap.differentiableAt _).comp x
    (directional_differentiableAt hU hf hx (b i))

/-- Symmetry of second derivatives. -/
theorem second_symm {f : E → F} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {x : E} (hx : x ∈ U) (v w : E) :
    fderiv ℂ (fderiv ℂ f) x v w = fderiv ℂ (fderiv ℂ f) x w v := by
  refine second_derivative_symmetric_of_eventually (𝕜 := ℂ) (f := f) (f' := fderiv ℂ f) ?_
    ((fderiv_differentiableOn hU hf).differentiableAt (hU.mem_nhds hx)).hasFDerivAt v w
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (hf.differentiableAt (hU.mem_nhds hy)).hasFDerivAt

end Finite

end

end DesignCount
