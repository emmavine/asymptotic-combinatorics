module

public import HamRows.Steps

/-!
# The sum of the principal minors of a matrix with all row and column sums `1`

`P = det (1 - X W)` is the generating polynomial of the principal minors, and `G = det (1 - X W + J / n)`. For `t ≠ 1` the matrix
`1 - t W + J / n` is `(1 - t W) (1 + J / (n (1 - t)))`, so `(1 - X) G = (2 - X) P`. The derivative at `1` gives `G(1) = -P'(1)`.
-/

@[expose] public section

namespace HamRows.Det

open Finset Polynomial
open scoped Classical

variable {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)

/-- `det (1 - X W)`, as a sum over the principal minors. -/
noncomputable def PP : ℝ[X] := ∑ S : Finset (Fin n), C ((-1) ^ S.card * (W.submatrix (Subtype.val : S → Fin n) Subtype.val).det) * X ^ S.card

theorem PP_eq : PP W = (1 + (X : ℝ[X]) • (-W).map C).det := by
  ext k
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  unfold PP
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_congr ?_ fun S _ => ?_
  · ext S; simp [mem_powersetCard, eq_comm]
  · rw [show (-W).submatrix (Subtype.val : S → Fin n) Subtype.val = -(W.submatrix (Subtype.val : S → Fin n) Subtype.val) from rfl,
      Matrix.det_neg, Fintype.card_coe]

noncomputable def GG : ℝ[X] := (1 + (X : ℝ[X]) • (-W).map C + (Matrix.of fun _ _ : Fin n => (n : ℝ)⁻¹).map C).det

theorem eval_PP (t : ℝ) : (PP W).eval t = (1 - t • W).det := by
  rw [PP_eq, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.one_apply, coe_evalRingHom, smul_eq_mul, eval_add, eval_mul, eval_X, eval_C]
  split_ifs <;> simp <;> ring

theorem eval_GG (t : ℝ) : (GG W).eval t = (1 - t • W + Matrix.of fun _ _ => (n : ℝ)⁻¹).det := by
  unfold GG
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.one_apply, Matrix.of_apply, coe_evalRingHom, smul_eq_mul, eval_add, eval_mul, eval_X, eval_C]
  split_ifs <;> simp <;> ring

/-- The rank one perturbation. -/
theorem rank_one (hn : 0 < n) (h : ∀ c, ∑ d, W c d = 1) {t : ℝ} (ht : t ≠ 1) :
    (1 - t) * (1 - t • W + Matrix.of fun _ _ => (n : ℝ)⁻¹).det = (2 - t) * (1 - t • W).det := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have u0 : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
  have e : 1 - t • W + Matrix.of (fun _ _ => (n : ℝ)⁻¹) = (1 - t • W) * (1 + Matrix.replicateCol Unit (fun _ : Fin n => (1 - t)⁻¹ * (n : ℝ)⁻¹) *
      Matrix.replicateRow Unit fun _ : Fin n => (1 : ℝ)) := by
    rw [mul_add, mul_one]
    congr 1
    ext i j
    rw [← Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_unique]
    simp only [Matrix.of_apply, Matrix.replicateRow_apply, mul_one, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [← sum_mul, sum_sub_distrib, ← mul_sum, h i]
    simp only [Matrix.one_apply, sum_ite_eq, mem_univ, if_true, mul_one]
    field_simp
  rw [e, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have s : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ (fun _ => (1 - t)⁻¹ * (n : ℝ)⁻¹) = (1 - t)⁻¹ := by
    simp only [dotProduct, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [s]
  field_simp
  ring

theorem minorSum : MinorSum := by
  intro n hn W h _
  have id : (1 - X) * GG W = (2 - X) * PP W := by
    refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {1}ᶜ) (fun t ht => ?_) (Set.Finite.infinite_compl (Set.finite_singleton 1)))
    have := rank_one W hn h (t := t) ht
    simp only [Set.mem_setOf_eq, eval_mul, eval_sub, eval_one, eval_X, eval_ofNat, eval_PP, eval_GG]
    exact this
  have p1 : (PP W).eval 1 = 0 := by
    have := congrArg (eval 1) id
    simp only [eval_mul, eval_sub, eval_one, eval_X, eval_ofNat] at this
    linarith
  have d := congrArg (fun q => eval 1 (derivative q)) id
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, derivative_ofNat, eval_add, eval_mul, eval_sub, eval_one, eval_X,
    eval_ofNat, eval_zero, p1] at d
  have g : (GG W).eval 1 = -(derivative (PP W)).eval 1 := by linarith
  rw [eval_GG, one_smul] at g
  rw [g]
  congr 1
  unfold PP
  rw [derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun S _ => ?_
  rw [derivative_C_mul, derivative_X_pow]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, eval_natCast]
  ring

end HamRows.Det
