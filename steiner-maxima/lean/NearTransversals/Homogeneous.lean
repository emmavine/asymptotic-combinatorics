module

public import NearTransversals.Endpoint
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

/-! The second derivative of a C² cubic homogeneous field grows at most linearly. -/

namespace NearTransversals.Prox

open Contour Metric

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Homogeneous (d : ℕ) (f : E → F) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t^d • f x

theorem Homogeneous.deriv {d : ℕ} {f : E → F} (h : Homogeneous (d+1) f) :
    Homogeneous d (fderiv ℝ f) := by
  intro t ht x
  have he : (fun y => f (t • y)) = t^(d+1) • f := funext (h t ht)
  apply smul_right_injective _ ht.ne'
  change t • fderiv ℝ f (t • x) = t • t ^ d • fderiv ℝ f x
  rw [← fderiv_comp_smul (f := f) (x := x) t, he, fderiv_const_smul_field, Pi.smul_apply, smul_smul, pow_succ']

variable [FiniteDimensional ℝ E]

theorem Homogeneous.growth {f : E → F} (h : Homogeneous 1 f) (hc : Continuous f) :
    LinearGrowth f := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun x => ?_⟩
  let t := 1 + ‖x‖
  have ht : 0 < t := by unfold t; positivity
  have hm : t⁻¹ • x ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      inv_mul_le_iff₀ ht, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have he := h t ht (t⁻¹ • x)
  rw [smul_inv_smul₀ ht.ne', pow_one] at he
  calc
    ‖f x‖ = t * ‖f (t⁻¹ • x)‖ := by
      exact (congrArg norm he).trans (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht])
    _ ≤ t * max 0 C := mul_le_mul_of_nonneg_left ((hC _ hm).trans (le_max_right _ _)) ht.le
    _ = _ := mul_comm _ _

theorem cubic_derivative_growth {f : E → F} (hf : ContDiff ℝ 2 f) (h : Homogeneous 3 f) :
    LinearGrowth (fderiv ℝ (fderiv ℝ f)) :=
  h.deriv.deriv.growth
    ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)

end

end NearTransversals.Prox
