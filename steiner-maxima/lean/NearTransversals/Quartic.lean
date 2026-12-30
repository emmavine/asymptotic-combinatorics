module

public import NearTransversals.Homogeneous
public import NearTransversals.Jacobian
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-!
# A cubic gradient arising from a quadratic map

For a symmetric bilinear map q the potential is a ‖q x x‖² / 4.
The two terms of its Hessian have distinct trace estimates.
-/

namespace NearTransversals.Prox

open Contour
open scoped RealInnerProductSpace

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure PositiveSquare (q : E →L[ℝ] E →L[ℝ] F) : Prop where
  symm : ∀ x y, q x y = q y x
  nonneg : ∀ x y, 0 ≤ ⟪q x x, q y y⟫

variable [CompleteSpace E] [CompleteSpace F]

def realAdjoint : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) where
  toFun := fun L => L.adjoint
  map_add' := fun L M => map_add ContinuousLinearMap.adjoint L M
  map_smul' := fun c L => by simp
  cont := ContinuousLinearMap.adjoint.continuous

variable (q : E →L[ℝ] E →L[ℝ] F) (a : ℝ)

def cubic (x : E) : E := a • (realAdjoint.comp q) x (q x x)

theorem cubic_inner (x y : E) :
    ⟪y,cubic q a x⟫ = a * ⟪q x y,q x x⟫ := by
  rw [cubic, real_inner_smul_right]
  exact congrArg (a * ·) (ContinuousLinearMap.adjoint_inner_right (q x) y (q x x))

theorem cubic_smooth : ContDiff ℝ 2 (cubic q a) :=
  contDiff_const.smul ((realAdjoint.comp q).contDiff.clm_apply
    (q.contDiff.clm_apply contDiff_id))

theorem cubic_homogeneous : Homogeneous 3 (cubic q a) := by
  intro t _ x
  simp only [cubic, map_smul, ContinuousLinearMap.smul_apply, smul_smul]
  ring_nf

theorem cubic_deriv (x v : E) :
    fderiv ℝ (cubic q a) x v =
      a • ((q x).adjoint (q x v + q v x) + (q v).adjoint (q x x)) := by
  let L := realAdjoint.comp q
  have hd : DifferentiableAt ℝ (fun y => q y y) x :=
    q.differentiableAt.clm_apply differentiableAt_id
  have he : cubic q a = a • (fun y => L y (q y y)) := rfl
  rw [he, fderiv_const_smul_field, Pi.smul_apply,
    fderiv_clm_apply L.differentiableAt hd, fderiv_clm_apply q.differentiableAt
    (show DifferentiableAt ℝ (fun y : E => y) x from differentiableAt_id), q.fderiv,
    L.fderiv, fderiv_id']
  rfl

variable {q a}

theorem PositiveSquare.bilinear (h : PositiveSquare q) (a : ℝ) (x v w : E) :
    ⟪v,fderiv ℝ (cubic q a) x w⟫ =
      a * (2 * ⟪q x v,q x w⟫ + ⟪q w v,q x x⟫) := by
  rw [cubic_deriv, real_inner_smul_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    inner_add_right, h.symm w x, two_mul]

theorem PositiveSquare.hessian (h : PositiveSquare q) (a : ℝ) (x v : E) :
    ⟪v,fderiv ℝ (cubic q a) x v⟫ =
      a * (2 * ‖q x v‖^2 + ⟪q v v,q x x⟫) := by
  rw [h.bilinear, real_inner_self_eq_norm_sq]

theorem PositiveSquare.symmetric (h : PositiveSquare q) (a : ℝ) :
    SymmetricField (cubic q a) := by
  intro x v w
  rw [real_inner_comm, h.bilinear, h.bilinear, real_inner_comm (q x v) (q x w), h.symm v w]

theorem PositiveSquare.positive (h : PositiveSquare q) (ha : 0 ≤ a) :
    PositiveField (cubic q a) where
  smooth := cubic_smooth _ _
  zero := by simp [cubic]
  positive x v := by
    rw [h.hessian]
    exact mul_nonneg ha (add_nonneg (by positivity) (h.nonneg v x))

variable [FiniteDimensional ℝ E]

theorem cubic_growth (q : E →L[ℝ] E →L[ℝ] F) (a : ℝ) :
    LinearGrowth (fderiv ℝ (fderiv ℝ (cubic q a))) :=
  cubic_derivative_growth (cubic_smooth q a) (cubic_homogeneous q a)

theorem PositiveSquare.small (h : PositiveSquare q) (ha : 0 ≤ a) (z : E) :
    a * ‖q (resolve (cubic q a) z) (resolve (cubic q a) z)‖^2 ≤ ‖z‖^2 := by
  have hp := h.positive ha
  have hb := hp.bounds z
  rw [← real_inner_self_eq_norm_sq, ← cubic_inner, ← hp.displacement_eq, sq]
  exact (real_inner_le_norm _ _).trans (mul_le_mul hb.1 hb.2 (norm_nonneg _) (norm_nonneg _))

end

end NearTransversals.Prox
