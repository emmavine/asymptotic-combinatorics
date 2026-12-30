module

public import NearTransversals.Resolvent
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

/-! First and second derivative estimates for the proximal map. -/

namespace NearTransversals.Prox

open Function
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {B : E → E}

theorem PositiveField.resolve_diff (h : PositiveField B) : Differentiable ℝ (resolve B) :=
  h.resolve_smooth.differentiable (by norm_num)

theorem PositiveField.displacement_smooth (h : PositiveField B) :
    ContDiff ℝ 2 (displacement B) := contDiff_id.sub h.resolve_smooth

/-- Differentiate the inverse equation without choosing coordinates. -/
theorem PositiveField.linearized (h : PositiveField B) (z v : E) :
    fderiv ℝ (resolve B) z v + fderiv ℝ B (resolve B z) (fderiv ℝ (resolve B) z v) = v := by
  have hh := (h.forward_smooth.differentiable (by norm_num) (resolve B z)).hasFDerivAt.comp z
    (h.resolve_diff z).hasFDerivAt
  have he : forward B ∘ resolve B = id := funext h.forward_resolve
  rw [he] at hh
  rw [← h.forward_deriv]
  exact congrArg (fun L : E →L[ℝ] E => L v) (hh.unique (hasFDerivAt_id _))

theorem PositiveField.displacement_deriv (h : PositiveField B) (z v : E) :
    fderiv ℝ (displacement B) z v =
      fderiv ℝ B (resolve B z) (fderiv ℝ (resolve B) z v) := by
  have he : displacement B = B ∘ resolve B := funext h.displacement_eq
  rw [he, fderiv_comp z (h.diff _) (h.resolve_diff z)]
  rfl

theorem PositiveField.split_deriv (h : PositiveField B) (z v : E) :
    fderiv ℝ (resolve B) z v + fderiv ℝ (displacement B) z v = v := by
  rw [h.displacement_deriv, h.linearized]

theorem PositiveField.deriv_bounds (h : PositiveField B) (z v : E) :
    ‖fderiv ℝ (resolve B) z v‖ ≤ ‖v‖ ∧ ‖fderiv ℝ (displacement B) z v‖ ≤ ‖v‖ := by
  have hpos := h.positive (resolve B z) (fderiv ℝ (resolve B) z v)
  have he := norm_add_bounds hpos
  rw [h.linearized] at he
  rwa [h.displacement_deriv]

theorem PositiveField.displacement_opNorm (h : PositiveField B) (z : E) :
    ‖fderiv ℝ (displacement B) z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [one_mul] using (h.deriv_bounds z v).2

theorem PositiveField.displacement_positive (h : PositiveField B) (z v : E) :
    ‖fderiv ℝ (displacement B) z v‖^2 ≤ ⟪v, fderiv ℝ (displacement B) z v⟫ := by
  have hp := h.positive (resolve B z) (fderiv ℝ (resolve B) z v)
  rw [← h.displacement_deriv] at hp
  have he := congrArg (fun y => ⟪y, fderiv ℝ (displacement B) z v⟫) (h.split_deriv z v)
  simp only [inner_add_left, real_inner_self_eq_norm_sq] at he
  linarith

/-- Real symmetry of the derivative of the field. -/
def SymmetricField (B : E → E) : Prop :=
  ∀ x v w, ⟪fderiv ℝ B x v,w⟫ = ⟪v,fderiv ℝ B x w⟫

theorem PositiveField.displacement_symmetric (h : PositiveField B)
    (hs : SymmetricField B) : SymmetricField (displacement B) := by
  intro z v w
  have he := hs (resolve B z) (fderiv ℝ (resolve B) z v) (fderiv ℝ (resolve B) z w)
  rw [← h.displacement_deriv, ← h.displacement_deriv] at he
  calc
    _ = ⟪fderiv ℝ (displacement B) z v,
          fderiv ℝ (resolve B) z w + fderiv ℝ (displacement B) z w⟫ := by rw [h.split_deriv]
    _ = ⟪fderiv ℝ (resolve B) z v + fderiv ℝ (displacement B) z v,
          fderiv ℝ (displacement B) z w⟫ := by rw [inner_add_left, inner_add_right, he]
    _ = _ := by rw [h.split_deriv]

/-- Comparison of the two quadratic forms. This directly controls the
trace in any real orthonormal basis. -/
theorem PositiveField.displacement_le (h : PositiveField B) (hs : SymmetricField B) (z v : E) :
    ⟪v, fderiv ℝ (displacement B) z v⟫ ≤ ⟪v, fderiv ℝ B (resolve B z) v⟫ := by
  let T := fderiv ℝ (resolve B) z
  let P := fderiv ℝ (displacement B) z
  let A := fderiv ℝ B (resolve B z)
  have he : T v + P v = v := h.split_deriv z v
  have he' : P v = A (T v) := h.displacement_deriv z v
  have hsum : A v = P v + A (P v) := by
    calc
      A v = A (T v + P v) := by rw [he]
      _ = _ := by rw [map_add, ← he']
  have hp : 0 ≤ ⟪v, A (P v)⟫ := by
    calc
      0 ≤ ‖P v‖ ^ 2 + ⟪P v,A (P v)⟫ :=
        add_nonneg (sq_nonneg _) (h.positive _ _)
      _ = ⟪T v + P v, A (P v)⟫ := by
        have ha : ⟪T v, A (P v)⟫ = ⟪P v,P v⟫ := by
          exact (hs _ _ _).symm.trans (congrArg (fun y => ⟪y,P v⟫) he'.symm)
        rw [inner_add_left, ha, real_inner_self_eq_norm_sq]
      _ = _ := by rw [he]
  change ⟪v,P v⟫ ≤ ⟪v,A v⟫
  rw [hsum, inner_add_right]
  exact le_add_of_nonneg_right hp

/-- Differentiate the linearized equation in a second direction. -/
theorem PositiveField.twice_linearized (h : PositiveField B) (z u v : E) :
    fderiv ℝ (fderiv ℝ (resolve B)) z u v +
    (fderiv ℝ B (resolve B z) (fderiv ℝ (fderiv ℝ (resolve B)) z u v) +
      fderiv ℝ (fderiv ℝ B) (resolve B z) (fderiv ℝ (resolve B) z u)
        (fderiv ℝ (resolve B) z v)) = 0 := by
  let T := fderiv ℝ (resolve B)
  let A := fderiv ℝ B
  let U := fun x => T x v
  have hT : Differentiable ℝ T :=
    (h.resolve_smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hA : Differentiable ℝ A :=
    (h.smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hU : Differentiable ℝ U := (ContinuousLinearMap.apply ℝ E v).differentiable.comp hT
  have hc : Differentiable ℝ (A ∘ resolve B) := hA.comp h.resolve_diff
  have eq : (fun x => U x + (A ∘ resolve B) x (U x)) = fun _ => v :=
    funext fun x => h.linearized x v
  have hd := congrArg (fun f : E → E => fderiv ℝ f z u) eq
  rw [fderiv_fun_add (hU z) ((hc z).clm_apply (hU z)),
    fderiv_clm_apply (hc z) (hU z), fderiv_comp z (hA _) (h.resolve_diff z),
    fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply] at hd
  have hu : fderiv ℝ U z = (ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ T z) :=
    ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp z (hT z).hasFDerivAt).fderiv
  rw [hu] at hd
  exact hd

theorem PositiveField.second_bound (h : PositiveField B) (z : E) :
    ‖fderiv ℝ (fderiv ℝ (resolve B)) z‖ ≤ ‖fderiv ℝ (fderiv ℝ B) (resolve B z)‖ := by
  let H := fderiv ℝ (fderiv ℝ B) (resolve B z)
  let T := fderiv ℝ (resolve B) z
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg H) ?_
  intro u
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  let y := fderiv ℝ (fderiv ℝ (resolve B)) z u v
  have he : y + fderiv ℝ B (resolve B z) y = -H (T u) (T v) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_assoc]
    exact h.twice_linearized z u v
  have ht (w) : ‖T w‖ ≤ ‖w‖ := (h.deriv_bounds z w).1
  calc
    ‖y‖ ≤ ‖y + fderiv ℝ B (resolve B z) y‖ := (norm_add_bounds (h.positive _ _)).1
    _ = ‖H (T u) (T v)‖ := by rw [he, norm_neg]
    _ ≤ ‖H (T u)‖ * ‖T v‖ := (H (T u)).le_opNorm _
    _ ≤ (‖H‖ * ‖T u‖) * ‖T v‖ := mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖H‖ * ‖u‖ * ‖v‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ht u) (norm_nonneg H)) (ht v)
        (norm_nonneg _) (by positivity)

end

end NearTransversals.Prox
