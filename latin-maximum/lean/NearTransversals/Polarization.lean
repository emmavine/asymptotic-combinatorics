module

public import NearTransversals.Quartic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-! Quadratic maps obtained by taking a matrix times its adjoint. -/

namespace NearTransversals.Prox

open Matrix Complex Finset
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι]

def pack : Matrix ι ι ℂ →ₗ[ℝ] Space (ι × ι) where
  toFun A := writeVec fun ij => A ij.1 ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pack_apply (A : Matrix ι ι ℂ) (i j : ι) :
    pack A (i,j) = A i j := rfl

theorem pack_inner (A B : Matrix ι ι ℂ) :
    ⟪pack A,pack B⟫ = (B * Aᴴ).trace.re := by
  rw [inner_coord, Fintype.sum_prod_type, Matrix.trace]
  simp only [pack_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def]

theorem pack_sq (A : Matrix ι ι ℂ) : ‖pack A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [pack_apply]

theorem pack_star (A : Matrix ι ι ℂ) : ‖pack Aᴴ‖ = ‖pack A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), pack_sq, pack_sq, sum_comm]
  simp only [conjTranspose_apply, norm_star]

theorem pack_product (A B : Matrix ι ι ℂ) :
    ⟪pack (Aᴴ * A), pack (Bᴴ * B)⟫ = ‖pack (A * Bᴴ)‖^2 := by
  rw [← real_inner_self_eq_norm_sq, pack_inner, pack_inner, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc (Bᴴ * B), Matrix.trace_mul_comm _ A]
  simp only [Matrix.mul_assoc]

def polar (A B : Matrix ι ι ℂ) : Space (ι × ι) :=
  (2⁻¹ : ℝ) • (pack (Aᴴ * B) + pack (Bᴴ * A))

theorem polar_comm (A B : Matrix ι ι ℂ) : polar A B = polar B A := by
  unfold polar
  rw [add_comm]

@[simp] theorem polar_self (A : Matrix ι ι ℂ) : polar A A = pack (Aᴴ * A) := by
  rw [polar, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem polar_bound (A B : Matrix ι ι ℂ) : ‖polar A B‖ ≤ ‖pack (Aᴴ * B)‖ := by
  have he : ‖pack (Bᴴ * A)‖ = ‖pack (Aᴴ * B)‖ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using pack_star (Aᴴ * B)
  rw [polar, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  linarith [norm_add_le (pack (Aᴴ * B)) (pack (Bᴴ * A))]

theorem polar_add (A B C : Matrix ι ι ℂ) : polar (A+B) C = polar A C + polar B C := by
  simp only [polar, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, map_add, smul_add]
  abel

theorem polar_smul (t : ℝ) (A B : Matrix ι ι ℂ) : polar (t • A) B = t • polar A B := by
  simp only [polar, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, map_smul,
    ← smul_add]
  exact smul_comm _ _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def continuousBilinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E →ₗ[ℝ] E →ₗ[ℝ] F) : E →L[ℝ] E →L[ℝ] F :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp q).toContinuousLinearMap

def matrixSquare (M : E →ₗ[ℝ] Matrix ι ι ℂ) : E →L[ℝ] E →L[ℝ] Space (ι × ι) :=
  continuousBilinear (LinearMap.mk₂ ℝ (fun x y => polar (M x) (M y))
    (fun x y z => by rw [map_add, polar_add])
    (fun c x y => by rw [map_smul, polar_smul])
    (fun x y z => by rw [map_add, polar_comm, polar_add, polar_comm (M y), polar_comm (M z)])
    (fun c x y => by rw [map_smul, polar_comm, polar_smul, polar_comm (M y)]))

theorem matrixSquare_apply (M : E →ₗ[ℝ] Matrix ι ι ℂ) (x y : E) :
    matrixSquare M x y = polar (M x) (M y) := rfl

theorem matrixSquare_positive (M : E →ₗ[ℝ] Matrix ι ι ℂ) :
    PositiveSquare (matrixSquare M) where
  symm _ _ := polar_comm _ _
  nonneg x y := by
    rw [matrixSquare_apply, matrixSquare_apply, polar_self, polar_self, pack_product]
    exact sq_nonneg _

end

end NearTransversals.Prox
