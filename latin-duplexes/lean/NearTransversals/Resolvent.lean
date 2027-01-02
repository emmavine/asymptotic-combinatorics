module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Group.CocompactMap
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Inversion of the identity plus a monotone field

Positivity of the derivative gives global injectivity. The image is
closed by properness and open by the inverse function theorem. This
avoids differentiating an implicitly chosen minimizer.
-/

namespace NearTransversals.Prox

open Filter Function Set
open scoped RealInnerProductSpace Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hypotheses on the scaled gradient of the quartic potential. -/
structure PositiveField (B : E → E) : Prop where
  smooth : ContDiff ℝ 2 B
  zero : B 0 = 0
  positive : ∀ x v, 0 ≤ ⟪v, fderiv ℝ B x v⟫

def forward (B : E → E) (x : E) := x + B x

def resolve (B : E → E) : E → E := invFun (forward B)

def displacement (B : E → E) (z : E) := z - resolve B z

variable {B : E → E}

theorem PositiveField.diff (h : PositiveField B) : Differentiable ℝ B :=
  h.smooth.differentiable (by norm_num)

theorem PositiveField.monotone (h : PositiveField B) (x y : E) :
    0 ≤ ⟪x-y, B x - B y⟫ := by
  let f (t : ℝ) := ⟪x-y, B (AffineMap.lineMap y x t)⟫
  have hd (t : ℝ) : HasDerivAt f
      (⟪x-y, fderiv ℝ B (AffineMap.lineMap y x t) (x-y)⟫) t := by
    have hl : HasDerivAt (fun s : ℝ => AffineMap.lineMap y x s) (x-y) t :=
      AffineMap.hasDerivAt_lineMap
    have hB := (h.diff (AffineMap.lineMap y x t)).hasFDerivAt.comp_hasDerivAt t hl
    simpa [f, Function.comp_def] using (hasDerivAt_const t (x-y)).inner ℝ hB
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun t => (hd t).differentiableAt) fun t => by
      rw [(hd t).deriv]
      exact h.positive _ _
  rw [inner_sub_right, sub_nonneg]
  simpa [f] using hm (show (0 : ℝ) ≤ 1 from zero_le_one)

theorem PositiveField.radial (h : PositiveField B) (x : E) : 0 ≤ ⟪x,B x⟫ := by
  simpa [h.zero] using h.monotone x 0

theorem norm_add_bounds {x y : E} (h : 0 ≤ ⟪x,y⟫) :
    ‖x‖ ≤ ‖x+y‖ ∧ ‖y‖ ≤ ‖x+y‖ := by
  have he := norm_add_sq_real x y
  constructor <;> nlinarith [norm_nonneg (x+y), sq_nonneg ‖x‖, sq_nonneg ‖y‖]

theorem PositiveField.expands (h : PositiveField B) (x y : E) :
    ‖x-y‖ ≤ ‖forward B x - forward B y‖ := by
  rw [forward, forward, add_sub_add_comm]
  exact (norm_add_bounds (h.monotone x y)).1

theorem PositiveField.injective (h : PositiveField B) : Injective (forward B) := by
  intro x y he
  have hh := h.expands x y
  rw [he, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hh
  exact hh

theorem PositiveField.forward_smooth (h : PositiveField B) : ContDiff ℝ 2 (forward B) :=
  contDiff_id.add h.smooth

theorem PositiveField.forward_deriv (h : PositiveField B) (x v : E) :
    fderiv ℝ (forward B) x v = v + fderiv ℝ B x v := by
  unfold forward
  rw [fderiv_fun_add (show DifferentiableAt ℝ (fun y : E => y) x from differentiableAt_id) (h.diff x), ContinuousLinearMap.add_apply]
  simp

theorem PositiveField.derivative_injective (h : PositiveField B) (x : E) :
    Injective (fderiv ℝ (forward B) x) := by
  intro v w he
  have hzero : fderiv ℝ (forward B) x (v-w) = 0 := by rw [map_sub, he, sub_self]
  rw [h.forward_deriv] at hzero
  have hh := (norm_add_bounds (h.positive x (v-w))).1
  rwa [hzero, norm_zero, norm_le_zero_iff, sub_eq_zero] at hh

variable [FiniteDimensional ℝ E]

def PositiveField.diffeq (h : PositiveField B) (x : E) : E ≃L[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ (forward B) x).toLinearMap
    (h.derivative_injective x)).toContinuousLinearEquiv

theorem PositiveField.deriv_at (h : PositiveField B) (x : E) :
    HasFDerivAt (forward B) (h.diffeq x : E →L[ℝ] E) x :=
  (h.forward_smooth.differentiable (by norm_num) x).hasFDerivAt

theorem PositiveField.surjective (h : PositiveField B) : Surjective (forward B) := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  have hopen : IsOpenMap (forward B) :=
    isOpenMap_of_hasStrictFDerivAt_equiv (f' := h.diffeq)
      fun x => h.forward_smooth.contDiffAt.hasStrictFDerivAt (h.deriv_at x) (by norm_num)
  have hc : IsProperMap (forward B) := by
    apply isProperMap_iff_tendsto_cocompact.mpr
    refine ⟨h.forward_smooth.continuous, tendsto_cocompact_cocompact_of_norm ?_⟩
    exact fun r => ⟨r, fun x hx => hx.trans_le (norm_add_bounds (h.radial x)).1⟩
  have hcl : IsClopen (range (forward B)) :=
    ⟨hc.isClosedMap.isClosed_range, hopen.isOpen_range⟩
  exact range_eq_univ.mp (hcl.eq_univ (range_nonempty _))

theorem PositiveField.resolve_forward (h : PositiveField B) (x : E) :
    resolve B (forward B x) = x := leftInverse_invFun h.injective x

theorem PositiveField.forward_resolve (h : PositiveField B) (z : E) :
    forward B (resolve B z) = z := invFun_eq (h.surjective z)

theorem PositiveField.resolve_smooth (h : PositiveField B) : ContDiff ℝ 2 (resolve B) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨x, rfl⟩ := h.surjective z
  have hs : ContDiffAt ℝ 2 (forward B) x := h.forward_smooth.contDiffAt
  have hne : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hi := hs.to_localInverse (h.deriv_at x) hne
  apply hi.congr_of_eventuallyEq
  exact (hs.hasStrictFDerivAt (h.deriv_at x) hne).localInverse_unique
    (Eventually.of_forall h.resolve_forward)

theorem PositiveField.displacement_eq (h : PositiveField B) (z : E) :
    displacement B z = B (resolve B z) := by
  have hh := h.forward_resolve z
  unfold forward at hh
  exact sub_eq_of_eq_add' hh.symm

theorem PositiveField.bounds (h : PositiveField B) (z : E) :
    ‖resolve B z‖ ≤ ‖z‖ ∧ ‖displacement B z‖ ≤ ‖z‖ := by
  rw [h.displacement_eq]
  have hb := norm_add_bounds (h.radial (resolve B z))
  rwa [← forward, h.forward_resolve] at hb

theorem PositiveField.pair_bound (h : PositiveField B) (z : E) :
    ‖displacement B z‖ ^ 2 ≤ ⟪z, displacement B z⟫ := by
  have he : z = resolve B z + displacement B z := by
    simp [displacement]
  have hh : 0 ≤ ⟪resolve B z, displacement B z⟫ := by
    rw [h.displacement_eq]
    exact h.radial _
  calc
    _ ≤ ⟪resolve B z + displacement B z, displacement B z⟫ := by
      rw [inner_add_left, real_inner_self_eq_norm_sq]
      exact le_add_of_nonneg_left hh
    _ = _ := congrArg (fun y => ⟪y,displacement B z⟫) he.symm

end

end NearTransversals.Prox
