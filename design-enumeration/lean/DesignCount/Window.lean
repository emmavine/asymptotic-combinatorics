module

public import DesignCount.Plane

@[expose] public section

/-!
# A cut-off change of variables

A holomorphic map which is close to the identity on a ball of radius `x/2` is replaced by a map of the
whole real space which agrees with it on the ball of radius `x/8` and is the identity outside the ball
of radius `x/4`. All bounds are independent of `x` (`exists_window`).
-/

namespace DesignCount

open Set Filter Topology Metric Finset

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inclusion of the real vectors. -/
def upMap (ι : Type*) [Fintype ι] : (ι → ℝ) →L[ℝ] ι → ℂ :=
  ContinuousLinearMap.pi fun a =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a)

theorem upMap_apply (y : ι → ℝ) : upMap ι y = up y := by funext a; simp [upMap, up]

theorem up_norm (y : ι → ℝ) : ‖up y‖ = ‖y‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_
    rw [up, Complex.norm_real]; exact norm_le_pi_norm y a
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_
    have := norm_le_pi_norm (up y) a
    rwa [up, Complex.norm_real] at this

theorem up_single (j : ι) : up (Pi.single j (1 : ℝ)) = unit j := by
  funext a
  by_cases h : a = j
  · subst h; simp [up, unit]
  · simp [up, unit, h]

/-- **The cut-off field.** -/
theorem exists_window (ι : Type*) [Fintype ι] [DecidableEq ι] : ∃ CG : ℝ, 0 ≤ CG ∧
    ∀ (x : ℝ) (T : (ι → ℂ) → ι → ℂ), 1 ≤ x → DifferentiableOn ℂ T (ball 0 (x / 2)) →
      (∀ u ∈ ball (0 : ι → ℂ) (x / 2), ‖T u - u‖ ≤ 1) →
      (∀ u ∈ ball (0 : ι → ℂ) (x / 2), ∀ a, ∑ b, ‖(fderiv ℂ T u (unit a) - unit a) b‖ ≤ 1) →
      ∃ G : (ι → ℝ) → ι → ℂ, ContDiff ℝ 1 G ∧ (∀ y, ‖fderiv ℝ G y‖ ≤ CG) ∧
        (∀ y, y ∉ closedBall (0 : ι → ℝ) (x / 4) → G y = 0) ∧ (∀ y, ‖G y‖ ≤ 1) ∧
        ∀ y, ‖y‖ < x / 8 → up y + G y = T (up y) ∧ fieldMatrix (fderiv ℝ G y) = excess T (up y) := by
  let η : ContDiffBump (0 : ι → ℝ) := ⟨1, 2, one_pos, by norm_num⟩
  have hηd : ContDiff ℝ 1 η := η.contDiff
  obtain ⟨A, hA⟩ := (hηd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (η.hasCompactSupport.fderiv ℝ)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine ⟨8 * A + Fintype.card ι, by positivity, fun x T hx hT hclose hcol => ?_⟩
  have hx0 : 0 < x := by linarith
  let ηx : (ι → ℝ) → ℝ := fun y => η ((8 / x) • y)
  have hηx : ContDiff ℝ 1 ηx := hηd.comp (by fun_prop)
  have hηone : ∀ y, ‖y‖ ≤ x / 8 → ηx y = 1 := by
    intro y hy
    refine η.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 8 / x * ‖y‖ ≤ 8 / x * (x / 8) := by gcongr
      _ = 1 := by field_simp
  have hηzero : ∀ y, x / 4 ≤ ‖y‖ → ηx y = 0 := by
    intro y hy
    refine η.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 : ℝ) = 8 / x * (x / 4) := by field_simp; norm_num
      _ ≤ 8 / x * ‖y‖ := by gcongr
  have hη0 : ∀ y, 0 ≤ ηx y := fun y => η.nonneg
  have hη1 : ∀ y, ηx y ≤ 1 := fun y => η.le_one
  have hηder : ∀ y v, |fderiv ℝ ηx y v| ≤ 8 * A * ‖v‖ := by
    intro y v
    have h₁ : HasFDerivAt ηx ((fderiv ℝ η ((8 / x) • y)).comp
        ((8 / x) • ContinuousLinearMap.id ℝ (ι → ℝ))) y :=
      ((hηd.differentiable one_ne_zero _).hasFDerivAt).comp y
        ((ContinuousLinearMap.id ℝ (ι → ℝ)).hasFDerivAt.const_smul (8 / x))
    rw [h₁.fderiv]
    change |fderiv ℝ η ((8 / x) • y) ((8 / x) • v)| ≤ _
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h₂ : 8 / x ≤ 8 := div_le_self (by norm_num) hx
    calc _ ≤ A * (8 * ‖v‖) := by gcongr; exact hA _
      _ = _ := by ring
  have hin : ∀ y : ι → ℝ, ‖y‖ < x / 2 → up y ∈ ball (0 : ι → ℂ) (x / 2) := fun y hy =>
    mem_ball_zero_iff.mpr (by rwa [up_norm])
  let H : (ι → ℝ) → ι → ℂ := fun y => T (up y) - up y
  have hHd : ∀ y : ι → ℝ, ‖y‖ < x / 2 → HasFDerivAt H
      (((fderiv ℂ T (up y)).restrictScalars ℝ).comp (upMap ι) - upMap ι) y := by
    intro y hy
    have hu : HasFDerivAt (up (ι := ι)) (upMap ι) y :=
      (upMap ι).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun y => (upMap_apply y).symm)
    exact (((hT.differentiableAt (isOpen_ball.mem_nhds (hin y hy))).hasFDerivAt.restrictScalars
      ℝ).comp y hu).sub hu
  have hT' : ContDiffOn ℝ 1 T (ball 0 (x / 2)) := by
    have : ContDiffOn ℂ 1 T (ball 0 (x / 2)) :=
      (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).mpr
        ⟨hT, by simp, contDiffOn_zero.mpr (fderiv_differentiableOn isOpen_ball hT).continuousOn⟩
    exact this.restrict_scalars ℝ
  have hupc : ContDiff ℝ 1 (up (ι := ι)) := by
    have : up (ι := ι) = upMap ι := funext fun y => (upMap_apply y).symm
    rw [this]; exact (upMap ι).contDiff
  have hHc : ∀ y : ι → ℝ, ‖y‖ < x / 2 → ContDiffAt ℝ 1 H y := fun y hy =>
    ((hT'.contDiffAt (isOpen_ball.mem_nhds (hin y hy))).comp y hupc.contDiffAt).sub
      hupc.contDiffAt
  let G : (ι → ℝ) → ι → ℂ := fun y => ηx y • H y
  have hGzero : ∀ y, x / 4 ≤ ‖y‖ → G y = 0 := fun y hy => by simp only [G, hηzero y hy, zero_smul]
  have hfar : ∀ y : ι → ℝ, x / 4 < ‖y‖ → G =ᶠ[𝓝 y] fun _ => 0 := by
    intro y hy
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hy] with y' hy'
    exact hGzero y' hy'.le
  refine ⟨G, contDiff_iff_contDiffAt.mpr fun y => ?_, fun y => ?_, fun y hy => hGzero y ?_,
    fun y => ?_, fun y hy => ⟨?_, ?_⟩⟩
  · rcases lt_or_ge ‖y‖ (x / 2) with hy | hy
    · exact hηx.contDiffAt.smul (hHc y hy)
    · exact contDiffAt_const.congr_of_eventuallyEq (hfar y (by linarith))
  · rcases lt_or_ge ‖y‖ (x / 2) with hy | hy
    · have hd := ((hηx.differentiable one_ne_zero y).hasFDerivAt).smul (hHd y hy)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hd' : fderiv ℝ G y v = ηx y • ((((fderiv ℂ T (up y)).restrictScalars ℝ).comp
          (upMap ι) - upMap ι) v) + (fderiv ℝ ηx y v) • H y := by
        have : HasFDerivAt G _ y := hd
        rw [this.fderiv]
        rfl
      rw [hd']
      have h₁ : ‖(((fderiv ℂ T (up y)).restrictScalars ℝ).comp (upMap ι) - upMap ι) v‖ ≤
          Fintype.card ι * ‖v‖ := by
        have e : (((fderiv ℂ T (up y)).restrictScalars ℝ).comp (upMap ι) - upMap ι) v =
            (fderiv ℂ T (up y) - ContinuousLinearMap.id ℂ (ι → ℂ)) (up v) := by
          change fderiv ℂ T (up y) (upMap ι v) - upMap ι v = _
          rw [upMap_apply]; rfl
        rw [e]
        have h₂ := columns_apply (M := fderiv ℂ T (up y) - ContinuousLinearMap.id ℂ (ι → ℂ))
          (fun a => hcol (up y) (hin y hy) a) (up v)
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b => ?_
        refine (single_le_sum (f := fun b => ‖(fderiv ℂ T (up y) -
          ContinuousLinearMap.id ℂ (ι → ℂ)) (up v) b‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ b)).trans (h₂.trans ?_)
        rw [one_mul]
        calc ∑ a, ‖up v a‖ ≤ ∑ _a : ι, ‖v‖ := sum_le_sum fun a _ =>
              (norm_le_pi_norm (up v) a).trans (up_norm v).le
          _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
      have h₃ : ‖H y‖ ≤ 1 := hclose _ (hin y hy)
      calc _ ≤ ‖ηx y • ((((fderiv ℂ T (up y)).restrictScalars ℝ).comp (upMap ι) - upMap ι) v)‖ +
            ‖(fderiv ℝ ηx y v) • H y‖ := norm_add_le _ _
        _ ≤ 1 * (Fintype.card ι * ‖v‖) + 8 * A * ‖v‖ * 1 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (hη0 y), Real.norm_eq_abs]
            have := hηder y v
            have := hη1 y
            gcongr
        _ = _ := by ring
    · rw [(hfar y (by linarith)).fderiv_eq]
      simp; positivity
  · rw [mem_closedBall_zero_iff, not_le] at hy; exact hy.le
  · rcases lt_or_ge ‖y‖ (x / 2) with hy | hy
    · simp only [G]
      rw [norm_smul, Real.norm_of_nonneg (hη0 y)]
      exact mul_le_one₀ (hη1 y) (norm_nonneg _) (hclose _ (hin y hy))
    · rw [hGzero y (by linarith), norm_zero]; exact zero_le_one
  · simp only [G, hηone y hy.le, one_smul, H]; abel
  · have hnear : G =ᶠ[𝓝 y] H := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hy] with y' hy'
      simp only [G, hηone y' hy'.le, one_smul]
    rw [hnear.fderiv_eq, (hHd y (by linarith)).fderiv]
    ext i j
    change (fderiv ℂ T (up y) (upMap ι (Pi.single j 1)) - upMap ι (Pi.single j 1)) i = _
    rw [upMap_apply, up_single]
    rfl

end

end DesignCount
