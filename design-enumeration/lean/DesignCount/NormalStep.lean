module

public import DesignCount.Radial

@[expose] public section

/-!
# One step towards the normal form

Let `S x = -B(x,x)/2 + R x` on a ball of `ℂ^ι` for the sup norm, where the partial derivatives
of `R` are at most `ε`. An explicit change of variables `x ↦ x + w x` turns `exp S`, Jacobian
included, into `exp (-B(x,x)/2 + R 0 + R' x)`, and the partial derivatives of `R'` are at most a
constant times `ε²/δ + L ε/δ²` on a ball which is smaller by `2 δ` (`step_identity`, `step_small`).
Here `L` bounds the sum of `|p_m| ‖ξ_m‖²` in a representation of `B⁻¹` by weighted vectors. The
dimension enters only through `L`.
-/

namespace DesignCount

open Metric Set Filter Topology Finset

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The coordinate vectors. -/
def unit (a : ι) : ι → ℂ := Pi.single a 1

/-- The covariance operator `ℓ ↦ ∑ p_m ℓ(ξ_m) ξ_m` of a finite family of weighted vectors.
The weights may be negative. -/
def cov (p : κ → ℝ) (ξ : κ → ι → ℂ) : ((ι → ℂ) →L[ℂ] ℂ) →L[ℂ] (ι → ℂ) :=
  ∑ m, (p m : ℂ) • (ContinuousLinearMap.apply ℂ ℂ (ξ m)).smulRight (ξ m)

theorem cov_apply (p : κ → ℝ) (ξ : κ → ι → ℂ) (l : (ι → ℂ) →L[ℂ] ℂ) :
    cov p ξ l = ∑ m, (p m * l (ξ m)) • ξ m := by
  simp [cov, ContinuousLinearMap.sum_apply, smul_smul]

/-- A quadratic form, its inverse as a covariance, and the sizes of both. -/
structure Frame (B : (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] ℂ) (p : κ → ℝ) (ξ : κ → ι → ℂ)
    (cS cB L : ℝ) : Prop where
  symm : ∀ u v, B u v = B v u
  inverse : ∀ l v, B (cov p ξ l) v = l v
  size : ∀ u v, ‖B u v‖ ≤ cB * (∑ a, ‖u a‖) * ‖v‖
  sup : ∀ l ε, (∀ a, ‖l (unit a)‖ ≤ ε) → ‖cov p ξ l‖ ≤ cS * ε
  sum : ∀ l, ∑ a, ‖cov p ξ l a‖ ≤ cS * ‖l‖
  spread : ∑ m, |p m| * ‖ξ m‖ ^ 2 ≤ L
  cS_nonneg : 0 ≤ cS
  cB_nonneg : 0 ≤ cB

/-- Holomorphic on a ball, with partial derivatives at most `ε`. -/
structure Small (f : (ι → ℂ) → ℂ) (ρ ε : ℝ) : Prop where
  diff : DifferentiableOn ℂ f (ball 0 ρ)
  partials : ∀ x ∈ ball (0 : ι → ℂ) ρ, ∀ a, ‖fderiv ℂ f x (unit a)‖ ≤ ε

theorem sum_unit (u : ι → ℂ) : u = ∑ a, u a • unit a := by
  funext b
  simp [unit, Finset.sum_apply, Pi.single_apply]

theorem apply_le_sum (l : (ι → ℂ) →L[ℂ] ℂ) {ε : ℝ} (h : ∀ a, ‖l (unit a)‖ ≤ ε) (u : ι → ℂ) :
    ‖l u‖ ≤ ε * ∑ a, ‖u a‖ := by
  conv_lhs => rw [sum_unit u, map_sum]
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h a) (norm_nonneg _)

section Step

variable (p : κ → ℝ) (ξ : κ → ι → ℂ) (B : (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] ℂ) (R : (ι → ℂ) → ℂ)

/-- The displacement. -/
def shift (x : ι → ℂ) : ι → ℂ := cov p ξ (fderiv ℂ (radial R) x)

/-- The derivative of the displacement. -/
def shiftDeriv (x : ι → ℂ) : Op ι := (cov p ξ).comp (fderiv ℂ (fderiv ℂ (radial R)) x)

/-- The new remainder. -/
def next (x : ι → ℂ) : ℂ :=
  -(1 / 2) * B (shift p ξ R x) (shift p ξ R x) + (R (x + shift p ξ R x) - R x) +
    radialLog detOne (shiftDeriv p ξ R x)

end Step

/-- The logarithm of the determinant. -/
theorem exp_logDet {A : Op ι} (hA : ‖A‖ < 1) :
    Complex.exp (radialLog detOne A) = detOne A := by
  have h := exp_radialLog (G := detOne (ι := ι)) (ρ := 1) detOne_differentiable.differentiableOn
    (fun y hy => detOne_ne_zero (mem_ball_zero_iff.mp hy)) (mem_ball_zero_iff.mpr hA)
  rw [detOne_zero, one_mul] at h
  exact h.symm

theorem clm_deriv {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : F →L[ℂ] G) {f : E → F} {f' : E →L[ℂ] F} {x : E} (h : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => T (f y)) (T.comp f') x := T.hasFDerivAt.comp x h

section Estimates

variable {B : (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] ℂ} {p : κ → ℝ} {ξ : κ → ι → ℂ} {cS cB L : ℝ}
  {R : (ι → ℂ) → ℂ} {ρ ε δ : ℝ} {x : ι → ℂ}

theorem radial_smooth (hR : Small R ρ ε) :
    DifferentiableOn ℂ (radial R) (ball 0 ρ) ∧
    DifferentiableOn ℂ (fderiv ℂ (radial R)) (ball 0 ρ) ∧
    DifferentiableOn ℂ (fderiv ℂ (fderiv ℂ (radial R))) (ball 0 ρ) := by
  have h₀ := radial_differentiableOn hR.diff
  have h₁ := fderiv_differentiableOn isOpen_ball h₀
  exact ⟨h₀, h₁, fderiv_differentiableOn isOpen_ball h₁⟩

theorem shift_hasFDerivAt (hR : Small R ρ ε) (hx : x ∈ ball (0 : ι → ℂ) ρ) :
    HasFDerivAt (shift p ξ R) (shiftDeriv p ξ R x) x :=
  (cov p ξ).hasFDerivAt.comp x
    (((radial_smooth hR).2.1.differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt)

theorem shift_norm (hF : Frame B p ξ cS cB L) (hR : Small R ρ ε)
    (hx : x ∈ ball (0 : ι → ℂ) ρ) : ‖shift p ξ R x‖ ≤ cS * ε :=
  hF.sup _ _ fun a => radial_bound hR.diff (fun y hy => hR.partials y hy a) hx

/-- The partial derivatives of the primitive, and their derivatives. -/
theorem partial_hasFDerivAt (hR : Small R ρ ε) (hx : x ∈ ball (0 : ι → ℂ) ρ) (a : ι) :
    HasFDerivAt (fun y => fderiv ℂ (radial R) y (unit a))
      (fderiv ℂ (fderiv ℂ (radial R)) x (unit a)) x := by
  have h := ((radial_smooth hR).2.1.differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt
  have h' := (ContinuousLinearMap.apply ℂ ℂ (unit a)).hasFDerivAt.comp x h
  refine h'.congr_fderiv ?_
  ext1 v
  exact second_symm isOpen_ball (radial_smooth hR).1 hx v (unit a)

theorem partial_differentiableOn (hR : Small R ρ ε) (a : ι) :
    DifferentiableOn ℂ (fun y => fderiv ℂ (radial R) y (unit a)) (ball 0 ρ) := fun _ hx =>
  (partial_hasFDerivAt hR hx a).differentiableAt.differentiableWithinAt

/-- Second derivatives in one coordinate direction. -/
theorem second_bound (hR : Small R ρ ε) (hδ : 0 < δ) (hx : x ∈ ball (0 : ι → ℂ) (ρ - δ)) (a : ι) :
    ‖fderiv ℂ (fderiv ℂ (radial R)) x (unit a)‖ ≤ 2 * ε / δ := by
  have hsub := ball_sub hx
  rw [← (partial_hasFDerivAt hR (hsub (mem_ball_self hδ)) a).fderiv]
  exact cauchy_bound hδ ((partial_differentiableOn hR a).mono hsub) fun y hy =>
    radial_bound hR.diff (fun z hz => hR.partials z hz a) (hsub hy)

/-- Third derivatives in one coordinate direction. -/
theorem third_bound (hR : Small R ρ ε) (hδ : 0 < δ) (hx : x ∈ ball (0 : ι → ℂ) (ρ - 2 * δ))
    (a : ι) (u v : ι → ℂ) :
    ‖fderiv ℂ (fderiv ℂ (fderiv ℂ (radial R))) x (unit a) u v‖ ≤
      4 * ε / δ ^ 2 * ‖u‖ * ‖v‖ := by
  have hx' : x ∈ ball (0 : ι → ℂ) (ρ - δ - δ) := by
    rwa [show ρ - δ - δ = ρ - 2 * δ by ring]
  have hsub := ball_sub hx'
  have hsub' : ball (0 : ι → ℂ) (ρ - δ) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  obtain ⟨h₀, h₁, h₂⟩ := radial_smooth hR
  have hxρ : x ∈ ball (0 : ι → ℂ) ρ := hsub' (hsub (mem_ball_self hδ))
  rw [second_symm isOpen_ball h₁ hxρ (unit a) u]
  let g : (ι → ℂ) → (ι → ℂ) →L[ℂ] ℂ := fun y => fderiv ℂ (fderiv ℂ (radial R)) y (unit a)
  have hg : HasFDerivAt g ((ContinuousLinearMap.apply ℂ ((ι → ℂ) →L[ℂ] ℂ) (unit a)).comp
      (fderiv ℂ (fderiv ℂ (fderiv ℂ (radial R))) x)) x := by
    have h := clm_deriv (F := (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] ℂ)
      (f := fderiv ℂ (fderiv ℂ (radial R))) (f' := fderiv ℂ (fderiv ℂ (fderiv ℂ (radial R))) x)
      (x := x) (ContinuousLinearMap.apply ℂ ((ι → ℂ) →L[ℂ] ℂ) (unit a))
      (h₂.differentiableAt (isOpen_ball.mem_nhds hxρ)).hasFDerivAt
    exact h
  have hgd : DifferentiableOn ℂ g (ball x δ) :=
    (h₂.mono (hsub.trans hsub')).clm_apply (differentiableOn_const _)
  have hb := cauchy_bound hδ hgd fun y hy => second_bound hR hδ (hsub hy) a
  have he : fderiv ℂ (fderiv ℂ (fderiv ℂ (radial R))) x u (unit a) v = fderiv ℂ g x u v := by
    rw [hg.fderiv]; rfl
  rw [he]
  calc ‖fderiv ℂ g x u v‖ ≤ ‖fderiv ℂ g x‖ * ‖u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ 2 * (2 * ε / δ) / δ * ‖u‖ * ‖v‖ := by gcongr
    _ = _ := by ring

theorem shiftDeriv_sum (hF : Frame B p ξ cS cB L) (hR : Small R ρ ε) (hδ : 0 < δ)
    (hx : x ∈ ball (0 : ι → ℂ) (ρ - δ)) (a : ι) :
    ∑ b, ‖shiftDeriv p ξ R x (unit a) b‖ ≤ cS * (2 * ε / δ) :=
  (hF.sum _).trans (mul_le_mul_of_nonneg_left (second_bound hR hδ hx a) hF.cS_nonneg)

theorem shiftDeriv_norm (hF : Frame B p ξ cS cB L) (hR : Small R ρ ε) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hx : x ∈ ball (0 : ι → ℂ) (ρ - δ)) : ‖shiftDeriv p ξ R x‖ ≤ cS * (2 * ε / δ) := by
  have hc := hF.cS_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h := hF.sup (fderiv ℂ (fderiv ℂ (radial R)) x v) (2 * ε / δ * ‖v‖) fun a => by
    have hxρ : x ∈ ball (0 : ι → ℂ) ρ := ball_subset_ball (by linarith) hx
    rw [second_symm isOpen_ball (radial_smooth hR).1 hxρ v (unit a)]
    exact ((fderiv ℂ (fderiv ℂ (radial R)) x (unit a)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (second_bound hR hδ hx a) (norm_nonneg _))
  calc ‖shiftDeriv p ξ R x v‖ ≤ cS * (2 * ε / δ * ‖v‖) := h
    _ = _ := by ring

/-- The change of variables, with its Jacobian. -/
theorem step_identity (hF : Frame B p ξ cS cB L) (hR : Small R ρ ε) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hs : 4 * (cS * ε) ≤ δ) (hx : x ∈ ball (0 : ι → ℂ) (ρ - δ)) :
    Complex.exp (-(1 / 2) * B (x + shift p ξ R x) (x + shift p ξ R x) +
        R (x + shift p ξ R x)) * detOne (shiftDeriv p ξ R x) =
      Complex.exp (-(1 / 2) * B x x + R 0 + next p ξ B R x) := by
  have hxρ : x ∈ ball (0 : ι → ℂ) ρ := ball_subset_ball (by linarith) hx
  have hn : ‖shiftDeriv p ξ R x‖ < 1 := by
    refine (shiftDeriv_norm hF hR hε hδ hx).trans_lt ?_
    have : cS * (2 * ε / δ) = 2 * (cS * ε) / δ := by ring
    rw [this, div_lt_one hδ]
    linarith
  rw [← exp_logDet hn, ← Complex.exp_add]
  congr 1
  have e₁ : B (shift p ξ R x) x = R x - R 0 := by
    rw [shift, hF.inverse, radial_euler hR.diff hxρ]
  have e₂ : B x (shift p ξ R x) = R x - R 0 := by rw [hF.symm, e₁]
  simp only [map_add, ContinuousLinearMap.add_apply, e₁, e₂, next]
  ring

/-- The trace of a product with a third derivative. -/
theorem trace_cov (T : Op ι) (Q : (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] ℂ) :
    LinearMap.trace ℂ (ι → ℂ) (T.comp ((cov p ξ).comp Q) : (ι → ℂ) →ₗ[ℂ] ι → ℂ) =
      ∑ m, p m * Q (T (ξ m)) (ξ m) := by
  have h : (T.comp ((cov p ξ).comp Q) : (ι → ℂ) →ₗ[ℂ] ι → ℂ) =
      ∑ m, (p m : ℂ) • LinearMap.smulRight
        ((ContinuousLinearMap.apply ℂ ℂ (ξ m)).comp Q : (ι → ℂ) →ₗ[ℂ] ℂ) (T (ξ m)) := by
    refine LinearMap.ext fun v => ?_
    change T (cov p ξ (Q v)) = _
    rw [cov_apply, map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun m _ => ?_
    rw [map_smul, mul_smul]
    rfl
  rw [h, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [map_smul, LinearMap.trace_smulRight]
  simp

/-- The new remainder is small. -/
theorem step_small (hF : Frame B p ξ cS cB L) (hR : Small R ρ ε) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hs : 4 * (cS * ε) ≤ δ) :
    Small (next p ξ B R) (ρ - 2 * δ)
      ((2 * cB * cS ^ 2 + 4 * cS) * ε ^ 2 / δ + 8 * L * ε / δ ^ 2) := by
  have hc := hF.cS_nonneg
  have hcB := hF.cB_nonneg
  have main : ∀ x ∈ ball (0 : ι → ℂ) (ρ - 2 * δ), DifferentiableAt ℂ (next p ξ B R) x ∧
      ∀ a, ‖fderiv ℂ (next p ξ B R) x (unit a)‖ ≤
        (2 * cB * cS ^ 2 + 4 * cS) * ε ^ 2 / δ + 8 * L * ε / δ ^ 2 := by
    intro x hx
    have hx₁ : x ∈ ball (0 : ι → ℂ) (ρ - δ) := ball_subset_ball (by linarith) hx
    have hxρ : x ∈ ball (0 : ι → ℂ) ρ := ball_subset_ball (by linarith) hx
    have hw := shift_norm hF hR hxρ
    have hwd := shift_hasFDerivAt (p := p) (ξ := ξ) hR hxρ
    have hn := shiftDeriv_norm hF hR hε hδ hx₁
    have hn2 : ‖shiftDeriv p ξ R x‖ ≤ 1 / 2 := by
      refine hn.trans ?_
      have : cS * (2 * ε / δ) = 2 * (cS * ε) / δ := by ring
      rw [this, div_le_iff₀ hδ]
      linarith
    have hn1 : ‖shiftDeriv p ξ R x‖ < 1 := by linarith
    have hy : x + shift p ξ R x ∈ ball (0 : ι → ℂ) (ρ - δ) := by
      rw [mem_ball_zero_iff] at hx ⊢
      have := norm_add_le x (shift p ξ R x)
      have h₀ : 0 ≤ cS * ε := by positivity
      linarith
    have hyρ : x + shift p ξ R x ∈ ball (0 : ι → ℂ) ρ := ball_subset_ball (by linarith) hy
    have hRx := (hR.diff.differentiableAt (isOpen_ball.mem_nhds hxρ)).hasFDerivAt
    have hRy := (hR.diff.differentiableAt (isOpen_ball.mem_nhds hyρ)).hasFDerivAt
    obtain ⟨-, h₁, h₂⟩ := radial_smooth hR
    -- the three derivatives
    have d₁ : HasFDerivAt (fun y => B (shift p ξ R y) (shift p ξ R y))
        ((B (shift p ξ R x)).comp (shiftDeriv p ξ R x) +
          (B.flip (shift p ξ R x)).comp (shiftDeriv p ξ R x)) x := by
      have hB : HasFDerivAt (fun y => B (shift p ξ R y)) (B.comp (shiftDeriv p ξ R x)) x :=
        B.hasFDerivAt.comp x hwd
      refine (hB.clm_apply hwd).congr_fderiv ?_
      ext1 v
      simp
    have d₂ : HasFDerivAt (fun y => R (y + shift p ξ R y) - R y)
        ((fderiv ℂ R (x + shift p ξ R x)).comp
          (ContinuousLinearMap.id ℂ (ι → ℂ) + shiftDeriv p ξ R x) - fderiv ℂ R x) x :=
      (hRy.comp x ((hasFDerivAt_id x).add hwd)).sub hRx
    have dW : HasFDerivAt (shiftDeriv p ξ R)
        ((ContinuousLinearMap.compL ℂ (ι → ℂ) ((ι → ℂ) →L[ℂ] ℂ) (ι → ℂ) (cov p ξ)).comp
          (fderiv ℂ (fderiv ℂ (fderiv ℂ (radial R))) x)) x := by
      have h := clm_deriv (F := (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] ℂ)
        (f := fderiv ℂ (fderiv ℂ (radial R)))
        (f' := fderiv ℂ (fderiv ℂ (fderiv ℂ (radial R))) x) (x := x)
        (ContinuousLinearMap.compL ℂ (ι → ℂ) ((ι → ℂ) →L[ℂ] ℂ) (ι → ℂ) (cov p ξ))
        (h₂.differentiableAt (isOpen_ball.mem_nhds hxρ)).hasFDerivAt
      exact h
    have hball : shiftDeriv p ξ R x ∈ ball (0 : Op ι) 1 := mem_ball_zero_iff.mpr hn1
    have hnz : ∀ A ∈ ball (0 : Op ι) 1, detOne A ≠ 0 := fun A hA =>
      detOne_ne_zero (mem_ball_zero_iff.mp hA)
    have d₃ := (((radialLog_differentiableOn (G := detOne (ι := ι)) (ρ := 1)
      detOne_differentiable.differentiableOn hnz).differentiableAt
        (isOpen_ball.mem_nhds hball)).hasFDerivAt).comp x dW
    have hd := ((d₁.const_mul (-(1 / 2) : ℂ)).add d₂).add d₃
    have hnext : HasFDerivAt (next p ξ B R) _ x := hd
    refine ⟨hnext.differentiableAt, fun a => ?_⟩
    rw [hnext.fderiv]
    have hsum := shiftDeriv_sum hF hR hδ hx₁ a
    set w := shift p ξ R x with hwdef
    set e := shiftDeriv p ξ R x (unit a) with hedef
    -- first term
    have b₁ : ‖B w e‖ ≤ 2 * cB * cS ^ 2 * ε ^ 2 / δ := by
      rw [hF.symm]
      refine (hF.size e w).trans ?_
      calc cB * (∑ b, ‖e b‖) * ‖w‖ ≤ cB * (cS * (2 * ε / δ)) * (cS * ε) := by gcongr
        _ = _ := by ring
    -- second term
    have b₂ : ‖fderiv ℂ R (x + w) (unit a) - fderiv ℂ R x (unit a)‖ ≤ 2 * cS * ε ^ 2 / δ := by
      have hg : DifferentiableOn ℂ (fun y => fderiv ℂ R y (unit a)) (ball 0 ρ) :=
        (fderiv_differentiableOn isOpen_ball hR.diff).clm_apply (differentiableOn_const _)
      have h := (convex_ball (0 : ι → ℂ) (ρ - δ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
        (f := fun y => fderiv ℂ R y (unit a)) (C := 2 * ε / δ) (x := x) (y := x + w)
        (fun y hy => hg.differentiableAt (isOpen_ball.mem_nhds
          (ball_subset_ball (by linarith) hy)))
        (fun y hy => cauchy_bound hδ (hg.mono (ball_sub hy)) fun z hz =>
          hR.partials z (ball_sub hy hz) a) hx₁ hy
      rw [add_sub_cancel_left] at h
      refine h.trans ?_
      calc 2 * ε / δ * ‖w‖ ≤ 2 * ε / δ * (cS * ε) := by gcongr
        _ = _ := by ring
    have b₃ : ‖fderiv ℂ R (x + w) e‖ ≤ 2 * cS * ε ^ 2 / δ := by
      refine (apply_le_sum _ (hR.partials _ hyρ) e).trans ?_
      calc ε * ∑ b, ‖e b‖ ≤ ε * (cS * (2 * ε / δ)) := by gcongr
        _ = _ := by ring
    -- third term
    obtain ⟨T, hT, hTn⟩ := exists_inverse hn1
    have b₄ : ‖fderiv ℂ (radialLog (detOne (ι := ι))) (shiftDeriv p ξ R x)
        ((cov p ξ).comp (fderiv ℂ (fderiv ℂ (fderiv ℂ (radial R))) x (unit a)))‖ ≤
        8 * L * ε / δ ^ 2 := by
      rw [fderiv_radialLog detOne_differentiable.differentiableOn hnz hball, fderiv_detOne hT,
        mul_div_cancel_left₀ _ (hnz _ hball), trace_cov]
      refine (norm_sum_le _ _).trans ?_
      have hm : ∀ m ∈ Finset.univ, ‖(p m : ℂ) *
          fderiv ℂ (fderiv ℂ (fderiv ℂ (radial R))) x (unit a) (T (ξ m)) (ξ m)‖ ≤
          8 * ε / δ ^ 2 * (|p m| * ‖ξ m‖ ^ 2) := by
        intro m _
        have ht : ‖T (ξ m)‖ ≤ 2 * ‖ξ m‖ := by
          have := hTn (ξ m)
          nlinarith [norm_nonneg (T (ξ m))]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hpm := abs_nonneg (p m)
        calc |p m| * ‖fderiv ℂ (fderiv ℂ (fderiv ℂ (radial R))) x (unit a) (T (ξ m)) (ξ m)‖
            ≤ |p m| * (4 * ε / δ ^ 2 * (2 * ‖ξ m‖) * ‖ξ m‖) := by
              refine mul_le_mul_of_nonneg_left ((third_bound hR hδ hx a _ _).trans ?_) hpm
              gcongr
          _ = _ := by ring
      refine (sum_le_sum hm).trans ?_
      rw [← mul_sum]
      calc 8 * ε / δ ^ 2 * ∑ m, |p m| * ‖ξ m‖ ^ 2 ≤ 8 * ε / δ ^ 2 * L := by
            gcongr
            exact hF.spread
        _ = _ := by ring
    -- conclusion
    have split : ((-(1 / 2) : ℂ) • ((B w).comp (shiftDeriv p ξ R x) +
          (B.flip w).comp (shiftDeriv p ξ R x)) +
        ((fderiv ℂ R (x + w)).comp (ContinuousLinearMap.id ℂ (ι → ℂ) + shiftDeriv p ξ R x) -
          fderiv ℂ R x) +
        (fderiv ℂ (radialLog (detOne (ι := ι))) (shiftDeriv p ξ R x)).comp
          ((ContinuousLinearMap.compL ℂ (ι → ℂ) ((ι → ℂ) →L[ℂ] ℂ) (ι → ℂ) (cov p ξ)).comp
            (fderiv ℂ (fderiv ℂ (fderiv ℂ (radial R))) x))) (unit a) =
        -(B w e) + (fderiv ℂ R (x + w) (unit a) - fderiv ℂ R x (unit a)) +
          fderiv ℂ R (x + w) e + fderiv ℂ (radialLog (detOne (ι := ι))) (shiftDeriv p ξ R x)
            ((cov p ξ).comp (fderiv ℂ (fderiv ℂ (fderiv ℂ (radial R))) x (unit a))) := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.id_apply, map_add, smul_eq_mul, ← hedef, hF.symm e w]
      ring
    refine (congrArg norm split).trans_le ?_
    refine (norm_add_le _ _).trans ?_
    have t₁ := norm_add_le (-(B w e) + (fderiv ℂ R (x + w) (unit a) - fderiv ℂ R x (unit a)))
      (fderiv ℂ R (x + w) e)
    have t₂ := norm_add_le (-(B w e)) (fderiv ℂ R (x + w) (unit a) - fderiv ℂ R x (unit a))
    rw [norm_neg] at t₂
    have : (2 * cB * cS ^ 2 + 4 * cS) * ε ^ 2 / δ = 2 * cB * cS ^ 2 * ε ^ 2 / δ +
        2 * cS * ε ^ 2 / δ + 2 * cS * ε ^ 2 / δ := by ring
    rw [this]
    linarith
  exact ⟨fun x hx => (main x hx).1.differentiableWithinAt, fun x hx => (main x hx).2⟩

end Estimates

end

end DesignCount
