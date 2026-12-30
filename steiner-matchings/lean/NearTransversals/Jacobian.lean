module

public import NearTransversals.Coordinates
public import NearTransversals.DetNorm

@[expose] public section

/-!
# Dimension-dependent Jacobian estimate

We bound the sum of the squared norms of the columns, then apply the
positive spectral estimate to the product with the adjoint. This costs
one additional factor 1/s, harmless when the localization gap is fixed.
-/

namespace NearTransversals.Prox

open Contour Complex Finset
open scoped RealInnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace on the underlying real Euclidean space, in the coordinate basis. -/
def realTraceAt (B : Space ι → Space ι) (x : Space ι) : ℝ :=
  ∑ i, (⟪axis i 1, fderiv ℝ B x (axis i 1)⟫ +
    ⟪axis i I, fderiv ℝ B x (axis i I)⟫)

variable {B : Space ι → Space ι} {s : ℝ}

theorem PositiveField.realTrace_nonneg (h : PositiveField B) (x : Space ι) :
    0 ≤ realTraceAt B x :=
  sum_nonneg fun _ _ => add_nonneg (h.positive _ _) (h.positive _ _)

theorem PositiveField.deform_unit_bound (h : PositiveField B) (hsym : SymmetricField B)
    (hs : 0 < s) (hs' : s ≤ 1) (z v : Space ι) (hv : ‖v‖ = 1) :
    ‖fderiv ℝ (deform B s) z v‖^2 ≤
      s^2 + 3 * ⟪v, fderiv ℝ B (resolve B z) v⟫ := by
  have hp := h.displacement_positive z v
  have hq := h.displacement_le hsym z v
  have hpos := (sq_nonneg _).trans hp
  rw [h.deform_deriv, norm_add_sq_real, norm_smul, hv, mul_one, Real.norm_eq_abs,
    abs_of_pos hs, real_inner_smul_left]
  linarith [mul_le_mul_of_nonneg_right hs' hpos]

theorem PositiveField.jac_sum_bound (h : PositiveField B) (hsym : SymmetricField B)
    (hs : 0 < s) (hs' : s ≤ 1) (z : Vec ι) :
    (∑ i, ∑ j, ‖jacColumns (deform B s) z i j‖^2) ≤
      Fintype.card ι * s^2 + 2 * realTraceAt B (resolve B (writeVec z)) := by
  let x := resolve B (writeVec z)
  have he : (Fintype.card ι : ℝ) * s^2 = ∑ _ : ι, s^2 := by simp
  rw [realTraceAt, he, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  apply (column_energy ((h.deform_smooth s).differentiable (by norm_num)) z i).trans
  have ha := h.deform_unit_bound hsym hs hs' (writeVec z) (axis i 1) (by simp)
  have hb := h.deform_unit_bound hsym hs hs' (writeVec z) (axis i I) (by simp)
  linarith [h.positive x (axis i 1), h.positive x (axis i I)]

theorem PositiveField.jac_bound (h : PositiveField B) (hsym : SymmetricField B)
    (hs : 0 < s) (hs' : s ≤ 1) (z : Vec ι) :
    ‖barJac (bar ∘ inCoords (deform B s)) z‖ ≤
      s ^ Fintype.card ι * Real.exp (realTraceAt B (resolve B (writeVec z)) / s^2) :=
  norm_det_le_of_square_sum (Matrix.of (jacColumns (deform B s) z)) hs
    (h.jac_sum_bound hsym hs hs' z)

/-- The dimension-free trace hypothesis produces a Gaussian weight. -/
theorem PositiveField.jac_bound_of_trace (h : PositiveField B) (hsym : SymmetricField B)
    (hs : 0 < s) (hs' : s ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (ht : ∀ x, realTraceAt B x ≤ K * ‖x‖^2) (z : Vec ι) :
    ‖barJac (bar ∘ inCoords (deform B s)) z‖ ≤
      s ^ Fintype.card ι * Real.exp (K * energy z / s^2) := by
  apply (h.jac_bound hsym hs hs' z).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (ht _).trans
  rw [← norm_write_sq]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (h.bounds _).1 _) hK

/-- After taking the modulus, the retained displacement term pays for
the radial powers and the remaining exponential is a product Gaussian. -/
theorem PositiveField.density_weight (h : PositiveField B) (hsym : SymmetricField B)
    (hs : 0 < s) (hs' : s ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (ht : ∀ x, realTraceAt B x ≤ K * ‖x‖^2) (z : Vec ι) :
    ‖exp (-(∑ i, z i * star (inCoords (deform B s) z i))) *
      barJac (bar ∘ inCoords (deform B s)) z‖ ≤
    s ^ Fintype.card ι * Real.exp (-(s - K / s^2) * energy z) *
      Real.exp (-(‖displacement B (writeVec z)‖^2)) := by
  rw [norm_mul, norm_exp, neg_re]
  apply (mul_le_mul_of_nonneg_left (h.jac_bound_of_trace hsym hs hs' hK ht z)
    (Real.exp_pos _).le).trans
  rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  have he := h.exponent s z
  simp only [Complex.star_def]
  rw [show K * energy z / s^2 = K / s^2 * energy z by ring]
  linarith

end

end NearTransversals.Prox
