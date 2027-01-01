module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Bounding the modulus of a complex determinant by a trace

Apply the elementary exponential inequality to the eigenvalues of
A A*. The bound does not require the matrix A itself to be Hermitian.
-/

namespace NearTransversals.Contour

open Finset Matrix
open scoped Matrix ComplexConjugate ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gram_det_norm (A : Matrix ι ι ℂ) :
    (A * Aᴴ).det = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
  rw [det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

theorem gram_trace_norm (A : Matrix ι ι ℂ) :
    (A * Aᴴ).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.star_def, Complex.mul_conj']

theorem gram_eigenvalues (A : Matrix ι ι ℂ) :
    ∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧ ‖A.det‖^2 = ∏ i, r i ∧
      (∑ i, ∑ j, ‖A i j‖^2) = ∑ i, r i := by
  have hh := Matrix.posSemidef_self_mul_conjTranspose A
  refine ⟨hh.1.eigenvalues, hh.eigenvalues_nonneg, ?_, ?_⟩
  · apply Complex.ofReal_injective
    rw [← gram_det_norm, hh.1.det_eq_prod_eigenvalues, Complex.ofReal_prod]
    rfl
  · apply Complex.ofReal_injective
    rw [← gram_trace_norm, hh.1.trace_eq_sum_eigenvalues, Complex.ofReal_sum]
    rfl

theorem prod_le_scaled_exp (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    {b : ℝ} (hb : 0 < b) :
    ∏ i, r i ≤ b ^ Fintype.card ι * Real.exp (((∑ i, r i) - Fintype.card ι * b) / b) := by
  calc
    _ ≤ ∏ i, b * Real.exp ((r i - b) / b) := by
      refine Finset.prod_le_prod₀ (fun i _ => hr i) fun i _ => ?_
      rw [← div_le_iff₀' hb]
      apply le_trans _ (Real.add_one_le_exp _)
      field_simp
      linarith
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, ← Finset.sum_div,
        sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]

/-- A trace excess at most 2T above the scalar baseline gives an
exponential determinant loss of at most exp(T / s²). -/
theorem norm_det_le_of_square_sum (A : Matrix ι ι ℂ) {s T : ℝ} (hs : 0 < s)
    (h : (∑ i, ∑ j, ‖A i j‖^2) ≤ Fintype.card ι * s^2 + 2*T) :
    ‖A.det‖ ≤ s ^ Fintype.card ι * Real.exp (T / s^2) := by
  obtain ⟨r, hr, hp, ht⟩ := gram_eigenvalues A
  apply (sq_le_sq₀ (norm_nonneg A.det) (by positivity)).mp
  rw [hp, mul_pow, ← pow_mul, mul_comm (Fintype.card ι), pow_mul, sq (Real.exp _),
    ← Real.exp_add]
  apply (prod_le_scaled_exp r hr (sq_pos_of_pos hs)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp, ← add_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hs)]
  linarith

end

end NearTransversals.Contour
