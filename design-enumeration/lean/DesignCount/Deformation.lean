module

public import Mathlib

@[expose] public section

/-!
# Deformation of a torus of integration

Let `I` be an entire function of several complex variables, periodic under a lattice of
real vectors, and let `V₁, V₂` be periodic real fields of class `C¹` with bounded derivatives.
Then the integral of `I` over a period does not change if the real torus is replaced by
its image under `θ ↦ θ + V₁ θ + i V₂ θ` (`torus_deformation`).

No differential form is used. For small real `s, t` the map `θ ↦ θ + s V₁ θ + t V₂ θ`
is a change of variables of the real torus. Both sides are entire in `s` and in `t`, and the
identity extends to `s = 1`, `t = i`.
-/

namespace DesignCount

open MeasureTheory Set Filter Topology

noncomputable section

/-! ## Parameter integrals -/

/-- An integral over a bounded set is entire in the parameter if the integrand is. -/
theorem entire_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {D : Set E} (hD : Bornology.IsBounded D)
    {F : ℂ → E → ℂ} (hF : Continuous fun p : ℂ × E => F p.1 p.2)
    (hd : ∀ x, Differentiable ℂ fun s => F s x) :
    Differentiable ℂ fun s => ∫ x in D, F s x ∂μ := by
  intro s₀
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hcomp : IsCompact (closure D) := hD.isCompact_closure
  have hfin : μ D < ⊤ := (measure_mono subset_closure).trans_lt hcomp.measure_lt_top
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hfin⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s₀ 2).prod hcomp).exists_bound_of_continuousOn
    hF.continuousOn
  have hc : ∀ s, Continuous (F s) := fun s => hF.comp (continuous_const.prodMk continuous_id)
  have hx : ∀ᵐ x ∂μ.restrict D, x ∈ closure D :=
    ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_mem isClosed_closure.measurableSet)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict D)
    (F := F) (F' := fun s x => deriv (fun s => F s x) s) (bound := fun _ => C)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable) ?_ ?_ ?_
    (integrable_const C) ?_).2.differentiableAt
  · refine Integrable.of_bound (hc s₀).aestronglyMeasurable C ?_
    filter_upwards [hx] with x hx
    exact hC (s₀, x) ⟨Metric.mem_closedBall_self (by norm_num), hx⟩
  · have h : Continuous (Function.uncurry fun (x : E) (s : ℂ) => F s x) :=
      hF.comp continuous_swap
    exact ((measurable_deriv_with_param h).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · filter_upwards [hx] with x hx s hs
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun s => F s x)
      (c := s) one_pos (hd x).diffContOnCl (C := C) fun z hz => by
        refine hC (z, x) ⟨?_, hx⟩
        rw [Metric.mem_closedBall]
        rw [Metric.mem_ball] at hs
        rw [mem_sphere_iff_norm, ← dist_eq_norm] at hz
        linarith [dist_triangle z s s₀]
    simpa using this
  · exact Eventually.of_forall fun x s _ => (hd x s).hasDerivAt

/-- An entire function which is constant on a real neighbourhood of `0` is constant. -/
theorem entire_const {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {η : ℝ} (hη : 0 < η)
    (h : ∀ s : ℝ, |s| < η → f s = c) (z : ℂ) : f z = c := by
  have h₁ : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have h₂ : AnalyticOnNhd ℂ (fun _ : ℂ => c) univ := fun z _ => analyticAt_const
  have h₃ : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = c := by
    have hev : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ), f s = c :=
      mem_nhdsWithin_of_mem_nhds (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with s hs
        exact h s (by simpa using hs))
    have hmap : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using hs
    exact hmap.frequently hev.frequently
  exact congrFun (h₁.eq_of_frequently_eq h₂ h₃) z

/-! ## The real change of variables -/

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem det_one_add_pos {A : E →L[ℝ] E} (hA : ‖A‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ E + A).det := by
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (ContinuousLinearMap.id ℝ E + t • A).det ≠ 0 := by
    intro t ht h
    obtain ⟨x, hx, hx0⟩ := (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'.symm |>
      fun h' => (Submodule.ne_bot_iff _).mp h'.symm
    have h₁ : x + t • A x = 0 := hx
    have h₂ : ‖x‖ = t * ‖A x‖ := by
      have := congrArg norm (eq_neg_of_add_eq_zero_left h₁)
      rwa [norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at this
    have h₃ : t * ‖A x‖ ≤ 1 * (‖A‖ * ‖x‖) :=
      mul_le_mul ht.2 (A.le_opNorm x) (norm_nonneg _) zero_le_one
    have h₄ : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    nlinarith
  have hcont : ContinuousOn (fun t : ℝ => (ContinuousLinearMap.id ℝ E + t • A).det)
      (Icc 0 1) :=
    (ContinuousLinearMap.continuous_det.comp (by fun_prop)).continuousOn
  by_contra hneg
  push Not at hneg
  have h0 : (ContinuousLinearMap.id ℝ E + (0 : ℝ) • A).det = 1 := by
    rw [zero_smul, add_zero]
    exact LinearMap.det_id
  have := intermediate_value_Icc' zero_le_one hcont (show (0 : ℝ) ∈ _ from
    ⟨by simpa using hneg, by rw [h0]; exact zero_le_one⟩)
  obtain ⟨t, ht, h⟩ := this
  exact hne t ht h

/-- Change of variables on a real torus by a small periodic perturbation of the identity. -/
theorem real_deformation {κ : Type*} [Finite κ] (b : Module.Basis κ ℝ E) {g : E → E}
    (hg : Differentiable ℝ g) {c : ℝ} (hc : c < 1) (hgc : ∀ x, ‖fderiv ℝ g x‖ ≤ c)
    (hper : ∀ l ∈ Submodule.span ℤ (range b), ∀ x, g (l + x) = g x)
    {f : E → ℂ} (hf : ∀ l ∈ Submodule.span ℤ (range b), ∀ x, f (l + x) = f x) :
    ∫ x in ZSpan.fundamentalDomain b,
        ((ContinuousLinearMap.id ℝ E + fderiv ℝ g x).det : ℂ) * f (x + g x) ∂μ =
      ∫ x in ZSpan.fundamentalDomain b, f x ∂μ := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hgc 0)
  have hlip : LipschitzWith ⟨c, hc0⟩ g :=
    lipschitzWith_of_nnnorm_fderiv_le hg fun x => hgc x
  have hap : ApproximatesLinearOn (fun x => x + g x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ ⟨c, hc0⟩ := by
    intro x _ y _
    have h : x + g x - (y + g y) -
        ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (x - y) = g x - g y := by
      simp; abel
    rw [h]
    simpa [dist_eq_norm] using hlip.dist_le_mul x y
  have hcN : Subsingleton E ∨ (⟨c, hc0⟩ : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
        rw [ContinuousLinearEquiv.refl_symm]
        exact ContinuousLinearMap.nnnorm_id
      rw [this, inv_one]
      exact NNReal.coe_lt_one.mp hc
  let Y : E ≃ₜ E := hap.toHomeomorph _ hcN
  have hY : ∀ x, Y x = x + g x := fun _ => rfl
  have hYl : ∀ l ∈ Submodule.span ℤ (range b), ∀ x, Y (l + x) = l + Y x := fun l hl x => by
    rw [hY, hY, hper l hl, add_assoc]
  have hder : ∀ x, HasFDerivAt Y (ContinuousLinearMap.id ℝ E + fderiv ℝ g x) x := fun x =>
    (hasFDerivAt_id x).add (hg x).hasFDerivAt
  have hm := ZSpan.fundamentalDomain_measurableSet b
  have hfund : IsAddFundamentalDomain (Submodule.span ℤ (range b))
      (Y '' ZSpan.fundamentalDomain b) μ := by
    refine IsAddFundamentalDomain.mk' (Y.measurableEmbedding.measurableSet_image.mpr
      hm).nullMeasurableSet fun x => ?_
    obtain ⟨l, hl, hu⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b (Y.symm x)
    have key : ∀ l : Submodule.span ℤ (range b), l +ᵥ x = Y (l +ᵥ Y.symm x) := fun l => by
      rw [Submodule.vadd_def, Submodule.vadd_def, vadd_eq_add, vadd_eq_add,
        hYl _ l.2, Y.apply_symm_apply]
    refine ⟨l, ⟨_, hl, (key l).symm⟩, fun l' hl' => hu l' ?_⟩
    obtain ⟨y, hy, hyl⟩ := hl'
    have : y = l' +ᵥ Y.symm x := Y.injective (hyl.trans (key l'))
    exact this ▸ hy
  have h₁ := integral_image_eq_integral_abs_det_fderiv_smul μ hm
    (fun x _ => (hder x).hasFDerivWithinAt) Y.injective.injOn f
  have hfund' : IsAddFundamentalDomain (Submodule.span ℤ (range b)).toAddSubgroup
      (Y '' ZSpan.fundamentalDomain b) μ := hfund
  have : Countable (Submodule.span ℤ (range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range b)))
  have h₂ := hfund'.setIntegral_eq (ZSpan.isAddFundamentalDomain' b μ)
    (f := f) fun l x => hf _ l.2 x
  rw [← h₂, h₁]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hp := det_one_add_pos ((hgc x).trans_lt hc)
  change _ = |(ContinuousLinearMap.id ℝ E + fderiv ℝ g x).det| • f (Y x)
  rw [abs_of_pos hp, Complex.real_smul, hY]

end Real

/-! ## The complex deformation -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real vector as a complex vector. -/
def up (x : ι → ℝ) : ι → ℂ := fun i => x i

theorem up_continuous : Continuous (up (ι := ι)) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

/-- The matrix of the derivative of a real field. -/
def jacobian (V : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : Matrix ι ι ℂ :=
  (LinearMap.toMatrix' (fderiv ℝ V x : (ι → ℝ) →ₗ[ℝ] ι → ℝ)).map Complex.ofReal

theorem jacobian_apply (V : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i j : ι) :
    jacobian V x i j = (fderiv ℝ V x (Pi.single j 1) i : ℝ) := by
  simp [jacobian, LinearMap.toMatrix'_apply]

theorem jacobian_continuous {V : (ι → ℝ) → ι → ℝ} (hV : ContDiff ℝ 1 V) :
    Continuous (jacobian V) := by
  refine continuous_matrix fun i j => ?_
  simp only [jacobian_apply]
  exact Complex.continuous_ofReal.comp ((continuous_apply i).comp
    ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const))

/-- The integrand on the deformed torus, with two complex parameters. -/
def pulled (I : (ι → ℂ) → ℂ) (V₁ V₂ : (ι → ℝ) → ι → ℝ) (s t : ℂ) (x : ι → ℝ) : ℂ :=
  (1 + s • jacobian V₁ x + t • jacobian V₂ x).det * I (up x + s • up (V₁ x) + t • up (V₂ x))

theorem pulled_continuous {I : (ι → ℂ) → ℂ} {V₁ V₂ : (ι → ℝ) → ι → ℝ}
    (hI : Differentiable ℂ I) (h₁ : ContDiff ℝ 1 V₁) (h₂ : ContDiff ℝ 1 V₂) :
    Continuous fun p : (ℂ × ℂ) × (ι → ℝ) => pulled I V₁ V₂ p.1.1 p.1.2 p.2 := by
  have j₁ := (jacobian_continuous h₁).comp (continuous_snd (X := ℂ × ℂ))
  have j₂ := (jacobian_continuous h₂).comp (continuous_snd (X := ℂ × ℂ))
  have u₁ := (up_continuous.comp h₁.continuous).comp (continuous_snd (X := ℂ × ℂ))
  have u₂ := (up_continuous.comp h₂.continuous).comp (continuous_snd (X := ℂ × ℂ))
  have u₀ := (up_continuous (ι := ι)).comp (continuous_snd (X := ℂ × ℂ))
  have s : Continuous fun p : (ℂ × ℂ) × (ι → ℝ) => p.1.1 := by fun_prop
  have t : Continuous fun p : (ℂ × ℂ) × (ι → ℝ) => p.1.2 := by fun_prop
  exact (((continuous_const.add (s.smul j₁)).add (t.smul j₂)).matrix_det).mul
    (hI.continuous.comp ((u₀.add (s.smul u₁)).add (t.smul u₂)))

theorem det_affine_differentiable (A B : Matrix ι ι ℂ) :
    Differentiable ℂ fun s : ℂ => (A + s • B).det := by
  simp only [Matrix.det_apply, Matrix.add_apply, Matrix.smul_apply]
  fun_prop

theorem pulled_left {I : (ι → ℂ) → ℂ} {V₁ V₂ : (ι → ℝ) → ι → ℝ} (hI : Differentiable ℂ I)
    (t : ℂ) (x : ι → ℝ) : Differentiable ℂ fun s => pulled I V₁ V₂ s t x := by
  unfold pulled
  refine Differentiable.mul ?_ (hI.comp (by fun_prop))
  have := det_affine_differentiable (1 + t • jacobian V₂ x) (jacobian V₁ x)
  simpa only [add_right_comm] using this

theorem pulled_right {I : (ι → ℂ) → ℂ} {V₁ V₂ : (ι → ℝ) → ι → ℝ} (hI : Differentiable ℂ I)
    (s : ℂ) (x : ι → ℝ) : Differentiable ℂ fun t => pulled I V₁ V₂ s t x := by
  unfold pulled
  exact (det_affine_differentiable (1 + s • jacobian V₁ x) (jacobian V₂ x)).mul
    (hI.comp (by fun_prop))

theorem fderiv_comb {V₁ V₂ : (ι → ℝ) → ι → ℝ} (h₁ : Differentiable ℝ V₁)
    (h₂ : Differentiable ℝ V₂) (s t : ℝ) (x : ι → ℝ) :
    fderiv ℝ (fun y => s • V₁ y + t • V₂ y) x = s • fderiv ℝ V₁ x + t • fderiv ℝ V₂ x :=
  (((h₁ x).hasFDerivAt.const_smul s).add ((h₂ x).hasFDerivAt.const_smul t)).fderiv

/-- For real parameters the complex Jacobian is the determinant of the real derivative. -/
theorem real_jacobian {V₁ V₂ : (ι → ℝ) → ι → ℝ} (h₁ : Differentiable ℝ V₁)
    (h₂ : Differentiable ℝ V₂) (s t : ℝ) (x : ι → ℝ) :
    (1 + (s : ℂ) • jacobian V₁ x + (t : ℂ) • jacobian V₂ x).det =
      ((ContinuousLinearMap.id ℝ (ι → ℝ) +
        fderiv ℝ (fun y => s • V₁ y + t • V₂ y) x).det : ℂ) := by
  rw [fderiv_comb h₁ h₂, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  refine Eq.trans ?_ (RingHom.map_det Complex.ofRealHom _).symm
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, jacobian_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, LinearMap.toMatrix'_apply, smul_eq_mul, Matrix.one_apply,
    Complex.ofRealHom_eq_coe]
  simp [Pi.single_apply, add_assoc]
  split_ifs <;> simp

/-- **Deformation of the torus.** -/
theorem torus_deformation {κ : Type*} [Finite κ] (b : Module.Basis κ ℝ (ι → ℝ))
    {I : (ι → ℂ) → ℂ} (hI : Differentiable ℂ I)
    (hIp : ∀ l ∈ Submodule.span ℤ (range b), ∀ z, I (up l + z) = I z)
    {V₁ V₂ : (ι → ℝ) → ι → ℝ} (h₁ : ContDiff ℝ 1 V₁) (h₂ : ContDiff ℝ 1 V₂)
    (hp₁ : ∀ l ∈ Submodule.span ℤ (range b), ∀ x, V₁ (l + x) = V₁ x)
    (hp₂ : ∀ l ∈ Submodule.span ℤ (range b), ∀ x, V₂ (l + x) = V₂ x)
    {L : ℝ} (hL₁ : ∀ x, ‖fderiv ℝ V₁ x‖ ≤ L) (hL₂ : ∀ x, ‖fderiv ℝ V₂ x‖ ≤ L) :
    ∫ x in ZSpan.fundamentalDomain b,
        (1 + jacobian V₁ x + Complex.I • jacobian V₂ x).det *
          I (up x + up (V₁ x) + Complex.I • up (V₂ x)) =
      ∫ x in ZSpan.fundamentalDomain b, I (up x) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hL₁ 0)
  have hD := ZSpan.fundamentalDomain_isBounded b
  have d₁ := h₁.differentiable (by norm_num)
  have d₂ := h₂.differentiable (by norm_num)
  let K : ℂ → ℂ → ℂ := fun s t => ∫ x in ZSpan.fundamentalDomain b, pulled I V₁ V₂ s t x
  let η : ℝ := (4 * (L + 1))⁻¹
  have hη : 0 < η := by positivity
  have small : ∀ s t : ℝ, |s| < η → |t| < η →
      K s t = ∫ x in ZSpan.fundamentalDomain b, I (up x) := by
    intro s t hs ht
    have hder : ∀ x, ‖fderiv ℝ (fun y => s • V₁ y + t • V₂ y) x‖ ≤ 1 / 2 := by
      intro x
      rw [fderiv_comb d₁ d₂]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have e₁ := mul_le_mul hs.le (hL₁ x) (norm_nonneg _) hη.le
      have e₂ := mul_le_mul ht.le (hL₂ x) (norm_nonneg _) hη.le
      have e₃ : η * L ≤ 1 / 4 := by
        have : η * (4 * (L + 1)) = 1 := inv_mul_cancel₀ (by positivity)
        nlinarith
      linarith
    have h := real_deformation (μ := volume) b (g := fun y => s • V₁ y + t • V₂ y)
      ((d₁.const_smul s).add (d₂.const_smul t)) (by norm_num : (1 / 2 : ℝ) < 1) hder
      (fun l hl x => by simp only [hp₁ l hl, hp₂ l hl]) (f := fun x => I (up x))
      fun l hl x => by
        have : up (l + x) = up l + up x := by funext i; simp [up]
        rw [this, hIp l hl]
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pulled]
    rw [real_jacobian d₁ d₂]
    congr 2
    funext i
    simp [up, add_assoc]
  have hc := pulled_continuous hI h₁ h₂
  have left : ∀ t : ℝ, |t| < η → ∀ s : ℂ,
      K s t = ∫ x in ZSpan.fundamentalDomain b, I (up x) := fun t ht =>
    entire_const (entire_integral hD (F := fun s x => pulled I V₁ V₂ s t x)
      (hc.comp (by fun_prop : Continuous fun p : ℂ × (ι → ℝ) => ((p.1, (t : ℂ)), p.2)))
      fun x => pulled_left hI _ x) hη fun s hs => small s t hs ht
  have right : ∀ s t : ℂ, K s t = ∫ x in ZSpan.fundamentalDomain b, I (up x) := fun s =>
    entire_const (entire_integral hD (F := fun t x => pulled I V₁ V₂ s t x)
      (hc.comp (by fun_prop : Continuous fun p : ℂ × (ι → ℝ) => ((s, p.1), p.2)))
      fun x => pulled_right hI s x) hη fun t ht => left t ht s
  simpa only [K, pulled, one_smul] using right 1 Complex.I

end

end DesignCount
