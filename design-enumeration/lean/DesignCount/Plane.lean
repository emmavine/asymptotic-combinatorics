module

public import DesignCount.Field

@[expose] public section

/-!
# Deformation of the whole space

The integral over `ℝ^ι` of an entire function does not change if the real space is replaced by its
image under `y ↦ y + V y`, for a field `V` of class `C¹` with compact support and complex
values (`plane_deformation`). The proof is the same as for the torus.
-/

namespace DesignCount

open MeasureTheory Set Filter Topology Metric

noncomputable section

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Change of variables by a small perturbation of the identity. -/
theorem real_plane {g : E → E} (hg : Differentiable ℝ g) {c : ℝ} (hc : c < 1)
    (hgc : ∀ x, ‖fderiv ℝ g x‖ ≤ c) (f : E → ℂ) :
    ∫ x, ((ContinuousLinearMap.id ℝ E + fderiv ℝ g x).det : ℂ) * f (x + g x) ∂μ =
      ∫ x, f x ∂μ := by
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
  have hder : ∀ x, HasFDerivAt Y (ContinuousLinearMap.id ℝ E + fderiv ℝ g x) x := fun x =>
    (hasFDerivAt_id x).add (hg x).hasFDerivAt
  have h₁ := integral_image_eq_integral_abs_det_fderiv_smul μ MeasurableSet.univ
    (fun x _ => (hder x).hasFDerivWithinAt) Y.injective.injOn f
  rw [image_univ, Y.surjective.range_eq, setIntegral_univ, setIntegral_univ] at h₁
  rw [h₁]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hp := det_one_add_pos ((hgc x).trans_lt hc)
  change _ = |(ContinuousLinearMap.id ℝ E + fderiv ℝ g x).det| • f (Y x)
  rw [abs_of_pos hp, Complex.real_smul, hY]

end Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The deformation with two real fields. -/
theorem plane_real_fields {f : (ι → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (hfi : Integrable fun x : ι → ℝ => f (up x))
    {V₁ V₂ : (ι → ℝ) → ι → ℝ} (h₁ : ContDiff ℝ 1 V₁) (h₂ : ContDiff ℝ 1 V₂)
    {L R : ℝ} (hL₁ : ∀ x, ‖fderiv ℝ V₁ x‖ ≤ L) (hL₂ : ∀ x, ‖fderiv ℝ V₂ x‖ ≤ L)
    (hs₁ : ∀ x, x ∉ closedBall (0 : ι → ℝ) R → V₁ x = 0)
    (hs₂ : ∀ x, x ∉ closedBall (0 : ι → ℝ) R → V₂ x = 0) :
    ∫ x, (1 + jacobian V₁ x + Complex.I • jacobian V₂ x).det *
        f (up x + up (V₁ x) + Complex.I • up (V₂ x)) = ∫ x : ι → ℝ, f (up x) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hL₁ 0)
  set D := closedBall (0 : ι → ℝ) R with hDdef
  have hD : Bornology.IsBounded D := isBounded_closedBall
  have hDm : MeasurableSet D := isClosed_closedBall.measurableSet
  have d₁ := h₁.differentiable (by norm_num)
  have d₂ := h₂.differentiable (by norm_num)
  have hc := pulled_continuous hf h₁ h₂
  -- outside the ball nothing happens
  have hout : ∀ s t : ℂ, ∀ x ∈ Dᶜ, pulled f V₁ V₂ s t x = f (up x) := by
    intro s t x hx
    have ho : Dᶜ ∈ 𝓝 x := isClosed_closedBall.isOpen_compl.mem_nhds hx
    have e₁ : fderiv ℝ V₁ x = 0 := by
      have : V₁ =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [ho] with y hy using hs₁ y hy
      rw [this.fderiv_eq]; simp
    have e₂ : fderiv ℝ V₂ x = 0 := by
      have : V₂ =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [ho] with y hy using hs₂ y hy
      rw [this.fderiv_eq]; simp
    have j₁ : jacobian V₁ x = 0 := by ext i j; rw [jacobian_apply, e₁]; simp
    have j₂ : jacobian V₂ x = 0 := by ext i j; rw [jacobian_apply, e₂]; simp
    have u₀ : up (0 : ι → ℝ) = 0 := by funext i; simp [up]
    rw [pulled, j₁, j₂, hs₁ x hx, hs₂ x hx, u₀]
    simp
  have hpi : ∀ s t : ℂ, IntegrableOn (pulled f V₁ V₂ s t) D := fun s t =>
    (Continuous.continuousOn (hc.comp (by fun_prop :
      Continuous fun x : ι → ℝ => ((s, t), x)))).integrableOn_compact (isCompact_closedBall _ _)
  have split : ∀ s t : ℂ, ∫ x, pulled f V₁ V₂ s t x =
      (∫ x in D, pulled f V₁ V₂ s t x) + ∫ x in Dᶜ, f (up x) := by
    intro s t
    have hi : Integrable (pulled f V₁ V₂ s t) := by
      rw [← integrableOn_univ, ← union_compl_self D]
      exact (hpi s t).union ((hfi.integrableOn).congr_fun (fun x hx => (hout s t x hx).symm)
        hDm.compl)
    rw [← integral_add_compl hDm hi, setIntegral_congr_fun hDm.compl (hout s t)]
  have split₀ : ∫ x : ι → ℝ, f (up x) = (∫ x in D, f (up x)) + ∫ x in Dᶜ, f (up x) :=
    (integral_add_compl hDm hfi).symm
  let K : ℂ → ℂ → ℂ := fun s t => ∫ x in D, pulled f V₁ V₂ s t x
  let η : ℝ := (4 * (L + 1))⁻¹
  have hη : 0 < η := by positivity
  have small : ∀ s t : ℝ, |s| < η → |t| < η → K s t = ∫ x in D, f (up x) := by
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
    have h := real_plane (μ := volume) (g := fun y => s • V₁ y + t • V₂ y)
      ((d₁.const_smul s).add (d₂.const_smul t)) (by norm_num : (1 / 2 : ℝ) < 1) hder
      (fun x => f (up x))
    have h' : ∫ x, pulled f V₁ V₂ s t x = ∫ x : ι → ℝ, f (up x) := by
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [pulled]
      rw [real_jacobian d₁ d₂]
      congr 2
      funext i
      simp [up, add_assoc]
    rw [split, split₀] at h'
    exact add_right_cancel h'
  have left : ∀ t : ℝ, |t| < η → ∀ s : ℂ, K s t = ∫ x in D, f (up x) := fun t ht =>
    entire_const (entire_integral hD (F := fun s x => pulled f V₁ V₂ s t x)
      (hc.comp (by fun_prop : Continuous fun p : ℂ × (ι → ℝ) => ((p.1, (t : ℂ)), p.2)))
      fun x => pulled_left hf _ x) hη fun s hs => small s t hs ht
  have right : ∀ s t : ℂ, K s t = ∫ x in D, f (up x) := fun s =>
    entire_const (entire_integral hD (F := fun t x => pulled f V₁ V₂ s t x)
      (hc.comp (by fun_prop : Continuous fun p : ℂ × (ι → ℝ) => ((s, p.1), p.2)))
      fun x => pulled_right hf s x) hη fun t ht => left t ht s
  have fin := split 1 Complex.I
  rw [show (∫ x in D, pulled f V₁ V₂ 1 Complex.I x) = ∫ x in D, f (up x) from right 1 Complex.I,
    ← split₀] at fin
  simpa only [pulled, one_smul] using fin

/-- The matrix of the real derivative of a field with complex values. -/
def fieldMatrix (G' : (ι → ℝ) →L[ℝ] ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => G' (Pi.single j 1) i

/-- **Deformation of the whole space.** -/
theorem plane_deformation {f : (ι → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (hfi : Integrable fun x : ι → ℝ => f (up x))
    {G : (ι → ℝ) → ι → ℂ} (hG : ContDiff ℝ 1 G) {L R : ℝ} (hL : ∀ x, ‖fderiv ℝ G x‖ ≤ L)
    (hs : ∀ x, x ∉ closedBall (0 : ι → ℝ) R → G x = 0) :
    ∫ x, (1 + fieldMatrix (fderiv ℝ G x)).det * f (up x + G x) = ∫ x : ι → ℝ, f (up x) := by
  let V₁ : (ι → ℝ) → ι → ℝ := fun θ a => (G θ a).re
  let V₂ : (ι → ℝ) → ι → ℝ := fun θ a => (G θ a).im
  have c₁ : ContDiff ℝ 1 V₁ := contDiff_pi.mpr fun a =>
    Complex.reCLM.contDiff.comp (contDiff_pi.mp hG a)
  have c₂ : ContDiff ℝ 1 V₂ := contDiff_pi.mpr fun a =>
    Complex.imCLM.contDiff.comp (contDiff_pi.mp hG a)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hd₁ : ∀ θ v a, fderiv ℝ V₁ θ v a = (fderiv ℝ G θ v a).re := by
    intro θ v a
    have h₁ : HasFDerivAt V₁ (ContinuousLinearMap.pi fun a => Complex.reCLM.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) a).comp (fderiv ℝ G θ))) θ := by
      refine hasFDerivAt_pi.mpr fun a => ?_
      exact Complex.reCLM.hasFDerivAt.comp θ
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) a).hasFDerivAt.comp θ
          ((hG.differentiable one_ne_zero θ).hasFDerivAt))
    rw [h₁.fderiv]; rfl
  have hd₂ : ∀ θ v a, fderiv ℝ V₂ θ v a = (fderiv ℝ G θ v a).im := by
    intro θ v a
    have h₁ : HasFDerivAt V₂ (ContinuousLinearMap.pi fun a => Complex.imCLM.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) a).comp (fderiv ℝ G θ))) θ := by
      refine hasFDerivAt_pi.mpr fun a => ?_
      exact Complex.imCLM.hasFDerivAt.comp θ
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) a).hasFDerivAt.comp θ
          ((hG.differentiable one_ne_zero θ).hasFDerivAt))
    rw [h₁.fderiv]; rfl
  have b₁ : ∀ θ, ‖fderiv ℝ V₁ θ‖ ≤ L := fun θ => by
    refine ContinuousLinearMap.opNorm_le_bound _ hL0 fun v => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [hd₁]
    exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ a).trans
      ((ContinuousLinearMap.le_opNorm _ v).trans (by gcongr; exact hL θ)))
  have b₂ : ∀ θ, ‖fderiv ℝ V₂ θ‖ ≤ L := fun θ => by
    refine ContinuousLinearMap.opNorm_le_bound _ hL0 fun v => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [hd₂]
    exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ a).trans
      ((ContinuousLinearMap.le_opNorm _ v).trans (by gcongr; exact hL θ)))
  have key := plane_real_fields (R := R) hf hfi c₁ c₂ b₁ b₂
    (fun x hx => by funext a; simp [V₁, hs x hx]) (fun x hx => by funext a; simp [V₂, hs x hx])
  rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  have hm : 1 + jacobian V₁ x + Complex.I • jacobian V₂ x = 1 + fieldMatrix (fderiv ℝ G x) := by
    ext i j
    rw [add_assoc, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
    congr 1
    rw [Matrix.smul_apply, jacobian_apply, jacobian_apply, hd₁, hd₂, smul_eq_mul,
      mul_comm Complex.I, Complex.re_add_im]
    rfl
  rw [hm]
  congr 2
  funext a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, up, V₁, V₂]
  rw [add_assoc, mul_comm Complex.I, Complex.re_add_im]

end

end DesignCount
