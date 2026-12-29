module

public import NearTransversals.ResolventDeriv
public import NearTransversals.Endpoint

@[expose] public section

/-! Regularity of the deformation s z + p(z) for the scaled gradient field. -/

namespace NearTransversals.Prox

open Contour
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {B : E → E}

def deform (B : E → E) (s : ℝ) (z : E) : E := s • z + displacement B z

theorem PositiveField.deform_smooth (h : PositiveField B) (s : ℝ) :
    ContDiff ℝ 2 (deform B s) :=
  (contDiff_const.smul contDiff_id).add h.displacement_smooth

theorem PositiveField.deform_deriv (h : PositiveField B) (s : ℝ) (z v : E) :
    fderiv ℝ (deform B s) z v = s • v + fderiv ℝ (displacement B) z v := by
  let L : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E
  change fderiv ℝ (fun x => L x + displacement B x) z v = _
  rw [fderiv_fun_add L.differentiableAt (h.displacement_smooth.differentiable
    (by norm_num) z), L.fderiv, ContinuousLinearMap.add_apply]
  rfl

theorem PositiveField.deform_second (h : PositiveField B) (s : ℝ) (z : E) :
    fderiv ℝ (fderiv ℝ (deform B s)) z = -fderiv ℝ (fderiv ℝ (resolve B)) z := by
  let L : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E + ContinuousLinearMap.id ℝ E
  have he : fderiv ℝ (deform B s) = fun x => L - fderiv ℝ (resolve B) x := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    rw [h.deform_deriv, ContinuousLinearMap.sub_apply]
    change s • v + fderiv ℝ (displacement B) x v =
      (s • v + v) - fderiv ℝ (resolve B) x v
    rw [add_sub_assoc]
    exact congrArg (s • v + ·) (eq_sub_of_add_eq' (h.split_deriv x v))
  rw [he, fderiv_const_sub]

theorem PositiveField.deform_growth (h : PositiveField B)
    (h₂ : LinearGrowth (fderiv ℝ (fderiv ℝ B))) (s : ℝ) :
    SmoothGrowth (deform B s) where
  smooth := h.deform_smooth s
  zero := by
    refine ⟨‖s‖ + 1, by positivity, fun z => ?_⟩
    unfold deform
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    nlinarith [(h.bounds z).2, norm_nonneg s]
  first := by
    refine ⟨‖s‖ + 1, by positivity, fun z => ?_⟩
    have hu : ‖fderiv ℝ (deform B s) z‖ ≤ ‖s‖ + 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [h.deform_deriv, add_mul, one_mul]
      exact (norm_add_le _ _).trans (add_le_add (norm_smul s v).le (h.deriv_bounds z v).2)
    exact hu.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg z)))
  second := by
    obtain ⟨C,hC,H⟩ := h₂
    refine ⟨C,hC,fun z => ?_⟩
    rw [h.deform_second, norm_neg (fderiv ℝ (fderiv ℝ (resolve B)) z)]
    exact (h.second_bound z).trans ((H _).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (h.bounds z).1 _) hC))

/-- The extra square in the real exponent is retained, since it is
required for the maximum of the radial factors in the localization. -/
theorem PositiveField.deform_coercive (h : PositiveField B) (s : ℝ) (z : E) :
    s * ‖z‖^2 + ‖displacement B z‖^2 ≤ ⟪z, deform B s z⟫ := by
  rw [deform, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact add_le_add_right (h.pair_bound z) _

end

end NearTransversals.Prox
