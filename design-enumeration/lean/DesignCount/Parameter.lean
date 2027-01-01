module

public import DesignCount.NormalForm

@[expose] public section

/-!
# The normal form depends holomorphically on a parameter

If the first remainder is holomorphic in a complex parameter and in the space variable together,
the same is true after every step (`joint_iterate`). If the parameter is replaced by its opposite
and the remainder is reflected, every step is reflected (`iterate_neg`).
-/

namespace DesignCount

open Metric Set Filter Topology MeasureTheory

noncomputable section

section Joint

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {Z r : ℝ}

/-- The domain. -/
def dom (E : Type*) [NormedAddCommGroup E] (Z r : ℝ) : Set (ℂ × E) := ball 0 Z ×ˢ ball 0 r

theorem dom_open (Z r : ℝ) : IsOpen (dom E Z r) := isOpen_ball.prod isOpen_ball

/-- The derivative in the space variable. -/
theorem slice_fderiv {G : ℂ × E → F} (hG : DifferentiableOn ℂ G (dom E Z r)) {P : ℂ × E}
    (hP : P ∈ dom E Z r) : HasFDerivAt (fun x => G (P.1, x))
      ((fderiv ℂ G P).comp (ContinuousLinearMap.inr ℂ ℂ E)) P.2 := by
  have h₁ := (hG.differentiableAt ((dom_open Z r).mem_nhds hP)).hasFDerivAt
  exact HasFDerivAt.comp (g := G) P.2 (by exact h₁) (hasFDerivAt_prodMk_right P.1 P.2)

theorem joint_fderiv {G : ℂ × E → F} (hG : DifferentiableOn ℂ G (dom E Z r)) :
    DifferentiableOn ℂ (fun P : ℂ × E => fderiv ℂ (fun x => G (P.1, x)) P.2) (dom E Z r) := by
  have h₁ : DifferentiableOn ℂ (fun P => (fderiv ℂ G P).comp (ContinuousLinearMap.inr ℂ ℂ E))
      (dom E Z r) :=
    (fderiv_differentiableOn (dom_open Z r) hG).clm_comp (differentiableOn_const _)
  exact h₁.congr fun P hP => (slice_fderiv hG hP).fderiv

/-- The radial primitive is holomorphic in both variables. -/
theorem joint_radial {Φ : ℂ × E → ℂ} (hΦ : DifferentiableOn ℂ Φ (dom E Z r)) :
    DifferentiableOn ℂ (fun P : ℂ × E => radial (fun x => Φ (P.1, x)) P.2) (dom E Z r) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  rintro ⟨z₀, x₀⟩ ⟨hz₀, hx₀⟩
  obtain ⟨Z₁, hZ₁, hZ₁'⟩ := exists_between (mem_ball_zero_iff.mp hz₀)
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_between (mem_ball_zero_iff.mp hx₀)
  have hr₁0 : 0 < r₁ := (norm_nonneg _).trans_lt hr₁
  have hK : closedBall (0 : ℂ) Z₁ ×ˢ closedBall (0 : E) r₁ ⊆ dom E Z r :=
    Set.prod_mono (closedBall_subset_ball hZ₁') (closedBall_subset_ball hr₁')
  have hWK : dom E Z₁ r₁ ⊆ closedBall (0 : ℂ) Z₁ ×ˢ closedBall (0 : E) r₁ :=
    Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  have hWO : dom E Z₁ r₁ ⊆ dom E Z r := hWK.trans hK
  have hfd := fderiv_differentiableOn (dom_open Z r) hΦ
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) Z₁).prod
    (isCompact_closedBall (0 : E) r₁)).exists_bound_of_continuousOn (hfd.continuousOn.mono hK)
  have hP₀ : ((z₀, x₀) : ℂ × E) ∈ dom E Z₁ r₁ :=
    ⟨mem_ball_zero_iff.mpr hZ₁, mem_ball_zero_iff.mpr hr₁⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hWK hP₀))
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp (dom_open (E := E) Z₁ r₁) _ hP₀
  let A : ℝ → ℂ × E →L[ℂ] ℂ × E := fun s =>
    (ContinuousLinearMap.fst ℂ ℂ E).prod ((s : ℂ) • ContinuousLinearMap.snd ℂ ℂ E)
  have hAv : ∀ s P, A s P = (P.1, (s : ℂ) • P.2) := fun s P => by simp [A]
  have hAm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ P ∈ dom E Z₁ r₁, A s P ∈ dom E Z₁ r₁ := by
    intro s hs P hP
    rw [hAv]
    exact ⟨hP.1, smul_mem hP.2 hs⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let g : ℂ × E → ℝ → ℂ := fun P s => (Φ (A s P) - Φ (A 0 P)) / s
  let g' : ℂ × E → ℝ → ℂ × E →L[ℂ] ℂ := fun P s =>
    (s : ℂ)⁻¹ • ((fderiv ℂ Φ (A s P)).comp (A s) - (fderiv ℂ Φ (A 0 P)).comp (A 0))
  have hder : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ P ∈ dom E Z₁ r₁, HasFDerivAt (fun P => g P s) (g' P s) P := by
    intro s hs P hP
    have d : ∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun P => Φ (A s P))
        ((fderiv ℂ Φ (A s P)).comp (A s)) P := fun s hs =>
      ((hΦ.differentiableAt ((dom_open Z r).mem_nhds (hWO (hAm s hs P hP)))).hasFDerivAt).comp P
        (A s).hasFDerivAt
    have h₁ := ((d s (Ioc_subset_Icc_self hs)).sub (d 0 h0)).const_smul (s : ℂ)⁻¹
    refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun P => ?_)
    simp [g, div_eq_inv_mul]
  have hgb : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ P ∈ dom E Z₁ r₁, ‖g P s‖ ≤ M * r₁ := by
    intro s hs P hP
    have hconv : Convex ℝ (dom E Z₁ r₁) := (convex_ball _ _).prod (convex_ball _ _)
    have h₁ := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
      (fun y hy => hΦ.differentiableAt ((dom_open Z r).mem_nhds (hWO hy)))
      (fun y hy => hM y (hWK hy)) (hAm 0 h0 P hP) (hAm s (Ioc_subset_Icc_self hs) P hP)
    have h₂ : ‖A s P - A 0 P‖ ≤ s * r₁ := by
      have : A s P - A 0 P = (0, (s : ℂ) • P.2) := by rw [hAv, hAv]; simp
      rw [this, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hP.2).le hs.1.le
    change ‖(Φ (A s P) - Φ (A 0 P)) / (s : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.1.le, div_le_iff₀ hs.1]
    calc _ ≤ M * (s * r₁) := h₁.trans (mul_le_mul_of_nonneg_left h₂ hM0)
      _ = _ := by ring
  have hAc : Continuous A := by
    have : A = fun s : ℝ => (ContinuousLinearMap.fst ℂ ℂ E).prod
        ((s : ℂ) • ContinuousLinearMap.snd ℂ ℂ E) := rfl
    have h₁ : ∀ s : ℝ, A s = (ContinuousLinearMap.inl ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ ℂ E) +
        (s : ℂ) • (ContinuousLinearMap.inr ℂ ℂ E).comp (ContinuousLinearMap.snd ℂ ℂ E) := by
      intro s; ext P <;> simp [A]
    rw [funext h₁]
    fun_prop
  have hAP : ∀ P, Continuous fun s => A s P := fun P => hAc.clm_apply continuous_const
  have hrad : (fun P : ℂ × E => radial (fun x => Φ (P.1, x)) P.2) =
      fun P => ∫ s in Ioc (0 : ℝ) 1, g P s := by
    funext P
    rw [radial, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [g, hAv, Complex.ofReal_zero, zero_smul]
  refine DifferentiableAt.differentiableWithinAt ?_
  rw [hrad]
  have hsub : ball ((z₀, x₀) : ℂ × E) (η / 2) ⊆ dom E Z₁ r₁ :=
    (ball_subset_ball (by linarith)).trans hball
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (F := g) (F' := g')
    (bound := fun _ => 2 * (M * r₁) / (η / 2)) (ball_mem_nhds _ (half_pos hη))
    ?_ ?_ ?_ ?_ (integrable_const _) ?_).differentiableAt
  · filter_upwards [ball_mem_nhds _ (half_pos hη)] with P hP
    have hP' := hsub hP
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ContinuousOn.div ?_ (by fun_prop) fun s hs => by exact_mod_cast hs.1.ne'
    refine ContinuousOn.sub ?_ continuousOn_const
    exact hΦ.continuousOn.comp (hAP P).continuousOn
      fun s hs => hWO (hAm s (Ioc_subset_Icc_self hs) P hP')
  · refine Integrable.of_bound ?_ (M * r₁) ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.div ?_ (by fun_prop) fun s hs => by exact_mod_cast hs.1.ne'
      refine ContinuousOn.sub ?_ continuousOn_const
      exact hΦ.continuousOn.comp (hAP _).continuousOn
        fun s hs => hWO (hAm s (Ioc_subset_Icc_self hs) _ hP₀)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hgb s hs _ hP₀
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    have hinv : ContinuousOn (fun s : ℝ => (s : ℂ)⁻¹) (Ioc 0 1) :=
      ContinuousOn.inv₀ (by fun_prop) fun s hs => by exact_mod_cast hs.1.ne'
    refine hinv.smul ?_
    refine ContinuousOn.sub ?_ continuousOn_const
    refine ContinuousOn.clm_comp ?_ hAc.continuousOn
    exact hfd.continuousOn.comp (hAP _).continuousOn
      fun s hs => hWO (hAm s (Ioc_subset_Icc_self hs) _ hP₀)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs P hP
    have hsub' : ball P (η / 2) ⊆ dom E Z₁ r₁ := by
      refine Subset.trans (fun y hy => ?_) hball
      rw [mem_ball] at hy hP ⊢
      linarith [dist_triangle y P (z₀, x₀)]
    rw [← (hder s hs P (hsub hP)).fderiv]
    exact cauchy_bound (half_pos hη) (fun y hy =>
      (hder s hs y (hsub' hy)).differentiableAt.differentiableWithinAt)
      fun y hy => hgb s hs y (hsub' hy)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs P hP
    exact hder s hs P (hsub hP)

end Joint

section Step

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {B : (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] ℂ} {p : κ → ℝ} {ξ : κ → ι → ℂ} {cS cB L : ℝ}
  {Z r ε δ ρ : ℝ}

/-- One step preserves holomorphy in both variables. -/
theorem joint_next (hF : Frame B p ξ cS cB L) {Φ : ℂ → (ι → ℂ) → ℂ}
    (hΦ : DifferentiableOn ℂ (fun P : ℂ × (ι → ℂ) => Φ P.1 P.2) (dom (ι → ℂ) Z r))
    (hsm : ∀ z ∈ ball (0 : ℂ) Z, Small (Φ z) r ε) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hs : 4 * (cS * ε) ≤ δ) :
    DifferentiableOn ℂ (fun P : ℂ × (ι → ℂ) => next p ξ B (Φ P.1) P.2)
      (dom (ι → ℂ) Z (r - 2 * δ)) := by
  have hc := hF.cS_nonneg
  have hsub : dom (ι → ℂ) Z (r - 2 * δ) ⊆ dom (ι → ℂ) Z r :=
    Set.prod_mono_right (ball_subset_ball (by linarith))
  have h₀ := joint_radial hΦ
  have h₁ := joint_fderiv h₀
  have h₂ := joint_fderiv h₁
  have hsh : DifferentiableOn ℂ (fun P : ℂ × (ι → ℂ) => shift p ξ (Φ P.1) P.2)
      (dom (ι → ℂ) Z r) := (cov p ξ).differentiable.comp_differentiableOn h₁
  have hsd : DifferentiableOn ℂ (fun P : ℂ × (ι → ℂ) => shiftDeriv p ξ (Φ P.1) P.2)
      (dom (ι → ℂ) Z r) :=
    (differentiableOn_const (cov p ξ)).clm_comp h₂
  have hin : ∀ P ∈ dom (ι → ℂ) Z (r - 2 * δ), P.2 + shift p ξ (Φ P.1) P.2 ∈
      ball (0 : ι → ℂ) r ∧ shiftDeriv p ξ (Φ P.1) P.2 ∈ ball (0 : Op ι) 1 := by
    rintro ⟨z, x⟩ ⟨hz, hx⟩
    have hx₁ : x ∈ ball (0 : ι → ℂ) (r - δ) := ball_subset_ball (by linarith) hx
    have hxr : x ∈ ball (0 : ι → ℂ) r := ball_subset_ball (by linarith) hx
    have hw := shift_norm hF (hsm z hz) hxr
    have hn := shiftDeriv_norm hF (hsm z hz) hε hδ hx₁
    have h₃ : 0 ≤ cS * ε := by positivity
    constructor
    · rw [mem_ball_zero_iff] at hx ⊢
      have := norm_add_le x (shift p ξ (Φ z) x)
      linarith
    · refine mem_ball_zero_iff.mpr (hn.trans_lt ?_)
      have : cS * (2 * ε / δ) = 2 * (cS * ε) / δ := by ring
      rw [this, div_lt_one hδ]; linarith
  have hsh' := hsh.mono hsub
  have hsd' := hsd.mono hsub
  have hlog : DifferentiableOn ℂ (radialLog (detOne (ι := ι))) (ball 0 1) :=
    radialLog_differentiableOn detOne_differentiable.differentiableOn fun A hA =>
      detOne_ne_zero (mem_ball_zero_iff.mp hA)
  have t₁ : DifferentiableOn ℂ (fun P : ℂ × (ι → ℂ) =>
      B (shift p ξ (Φ P.1) P.2) (shift p ξ (Φ P.1) P.2)) (dom (ι → ℂ) Z (r - 2 * δ)) :=
    (B.differentiable.comp_differentiableOn hsh').clm_apply hsh'
  have t₂ : DifferentiableOn ℂ (fun P : ℂ × (ι → ℂ) => Φ P.1 (P.2 + shift p ξ (Φ P.1) P.2))
      (dom (ι → ℂ) Z (r - 2 * δ)) := by
    have hm : DifferentiableOn ℂ (fun P : ℂ × (ι → ℂ) =>
        ((P.1, P.2 + shift p ξ (Φ P.1) P.2) : ℂ × (ι → ℂ))) (dom (ι → ℂ) Z (r - 2 * δ)) :=
      differentiableOn_fst.prodMk (differentiableOn_snd.add hsh')
    exact hΦ.comp hm fun P hP => ⟨hP.1, (hin P hP).1⟩
  have t₃ : DifferentiableOn ℂ (fun P : ℂ × (ι → ℂ) =>
      radialLog detOne (shiftDeriv p ξ (Φ P.1) P.2)) (dom (ι → ℂ) Z (r - 2 * δ)) :=
    hlog.comp hsd' fun P hP => (hin P hP).2
  exact ((t₁.const_mul (-(1 / 2) : ℂ)).add (t₂.sub (hΦ.mono hsub))).add t₃

/-- **All steps are holomorphic in both variables.** -/
theorem joint_iterate (hF : Frame B p ξ cS cB L) {Φ : ℂ → (ι → ℂ) → ℂ}
    (hΦ : DifferentiableOn ℂ (fun P : ℂ × (ι → ℂ) => Φ P.1 P.2) (dom (ι → ℂ) Z ρ))
    (hsm : ∀ z ∈ ball (0 : ℂ) Z, Small (Φ z) ρ ε) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hs : 4 * (cS * ε) ≤ δ) (hL : 0 ≤ L) (hη : gain cS cB L ε δ ≤ 1) (k : ℕ) :
    DifferentiableOn ℂ (fun P : ℂ × (ι → ℂ) => iterate p ξ B (Φ P.1) k P.2)
      (dom (ι → ℂ) Z (ρ - 2 * k * δ)) := by
  have hc := hF.cS_nonneg
  have hcB := hF.cB_nonneg
  have hη0 : 0 ≤ gain cS cB L ε δ := by rw [gain]; positivity
  induction k with
  | zero => simpa [iterate] using hΦ
  | succ k ih =>
    have hle : gain cS cB L ε δ ^ k * ε ≤ ε := mul_le_of_le_one_left hε (pow_le_one₀ hη0 hη)
    have h := joint_next hF ih (fun z hz =>
      (normal_iterate hF (hsm z hz) hε hδ hs hL hη k).small) (by positivity) hδ
      (le_trans (by gcongr) hs)
    have hr : ρ - 2 * ((k + 1 : ℕ) : ℝ) * δ = ρ - 2 * k * δ - 2 * δ := by push_cast; ring
    rw [hr]
    exact h

/-- The constant is holomorphic in the parameter. -/
theorem constant_differentiable (hF : Frame B p ξ cS cB L) {Φ : ℂ → (ι → ℂ) → ℂ}
    (hΦ : DifferentiableOn ℂ (fun P : ℂ × (ι → ℂ) => Φ P.1 P.2) (dom (ι → ℂ) Z ρ))
    (hsm : ∀ z ∈ ball (0 : ℂ) Z, Small (Φ z) ρ ε) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hs : 4 * (cS * ε) ≤ δ) (hL : 0 ≤ L) (hη : gain cS cB L ε δ ≤ 1) (k : ℕ)
    (hρ : 2 * k * δ < ρ) :
    DifferentiableOn ℂ (fun z => constant p ξ B (Φ z) (k + 1)) (ball 0 Z) := by
  have hall : ∀ j ≤ k, DifferentiableOn ℂ (fun z => iterate p ξ B (Φ z) j 0) (ball 0 Z) := by
    intro j hj
    have h := joint_iterate hF hΦ hsm hε hδ hs hL hη j
    have hm : DifferentiableOn ℂ (fun z : ℂ => ((z, 0) : ℂ × (ι → ℂ))) (ball 0 Z) := by fun_prop
    refine h.comp hm fun z hz => ⟨hz, mem_ball_self ?_⟩
    have : (j : ℝ) ≤ k := by exact_mod_cast hj
    nlinarith
  have : ∀ j ≤ k + 1, DifferentiableOn ℂ (fun z => constant p ξ B (Φ z) j) (ball 0 Z) := by
    intro j
    induction j with
    | zero => intro _; exact differentiableOn_const _
    | succ j ih => intro hj; exact (ih (by omega)).add (hall j (by omega))
  exact this _ le_rfl

/-! ## Reflection -/

theorem fderiv_reflect {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (x : E) :
    fderiv ℂ (fun y => f (-y)) x = -fderiv ℂ f (-x) := by
  have h := (ContinuousLinearEquiv.neg ℂ (M := E)).comp_right_fderiv (f := f) (x := x)
  have e : f ∘ (ContinuousLinearEquiv.neg ℂ (M := E)) = fun y => f (-y) := rfl
  rw [e] at h
  rw [h]
  ext v
  simp

theorem radial_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ) :
    radial (fun y => f (-y)) = fun y => radial f (-y) := by
  funext x; simp [radial]

theorem next_reflect (R : (ι → ℂ) → ℂ) :
    next p ξ B (fun y => R (-y)) = fun y => next p ξ B R (-y) := by
  funext x
  have h₁ : shift p ξ (fun y => R (-y)) x = -shift p ξ R (-x) := by
    rw [shift, radial_reflect, fderiv_reflect, map_neg, shift]
  have h₂ : shiftDeriv p ξ (fun y => R (-y)) x = shiftDeriv p ξ R (-x) := by
    have : fderiv ℂ (radial fun y => R (-y)) = fun y => -fderiv ℂ (radial R) (-y) := by
      funext y; rw [radial_reflect, fderiv_reflect]
    rw [shiftDeriv, this, fderiv_fun_neg, fderiv_reflect, neg_neg, shiftDeriv]
  rw [next, h₁, h₂, next]
  have h₃ : -(x + -shift p ξ R (-x)) = -x + shift p ξ R (-x) := by abel
  rw [h₃]
  simp

theorem iterate_reflect (R : (ι → ℂ) → ℂ) (k : ℕ) :
    iterate p ξ B (fun y => R (-y)) k = fun y => iterate p ξ B R k (-y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate, ih, next_reflect]; rfl

theorem constant_reflect (R : (ι → ℂ) → ℂ) (k : ℕ) :
    constant p ξ B (fun y => R (-y)) k = constant p ξ B R k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [constant, ih, iterate_reflect, neg_zero]

/-- The zero remainder stays zero. -/
theorem iterate_zero (k : ℕ) : iterate p ξ B (0 : (ι → ℂ) → ℂ) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate, ih]
    have h₀ : radial (0 : (ι → ℂ) → ℂ) = 0 := by funext x; simp [radial]
    funext x
    have h₁ : shift p ξ (0 : (ι → ℂ) → ℂ) x = 0 := by rw [shift, h₀]; simp
    have h₂ : shiftDeriv p ξ (0 : (ι → ℂ) → ℂ) x = 0 := by rw [shiftDeriv, h₀]; simp
    rw [next, h₁, h₂]
    simp [radialLog, radial]

theorem constant_zero (k : ℕ) : constant p ξ B (0 : (ι → ℂ) → ℂ) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [constant, ih, iterate_zero]; simp

end Step

end

end DesignCount
