module

public import SteinerMatchings.Slices.Trace

@[expose] public section

/-! Trilinear estimates for rectangular slices. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox Matrix Complex
open scoped RealInnerProductSpace

namespace Slices

variable {ι β γ : Type*} [Fintype ι] [Fintype β] [Fintype γ]

theorem vector_sharp (A : Matrix β γ ℂ) (z : γ → ℂ) :
    ∑ i, ‖(A *ᵥ z) i‖^2 ≤ ‖pack (Aᴴ * A)‖ * ‖writeVec z‖^2 := by
  have he : ‖writeVec (star z)‖ = ‖writeVec z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp
  rw [← dot_self, Matrix.star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  simpa only [he, sq, mul_assoc] using form_bound (Aᴴ * A) (star z) z

def triple (T : Array ι β γ) (x : Space ι) (y : Space β) (z : Space γ) : ℂ :=
  readVec y ⬝ᵥ (matrix T x) *ᵥ readVec z

theorem triple_sum (T : Array ι β γ) (x : Space ι) (y : Space β) (z : Space γ) :
    triple T x y z = ∑ i, ∑ j, ∑ k, T i j k * x i * y j * z k := by
  simp only [triple, dotProduct, Matrix.mulVec, readVec_apply, matrix_apply, sum_mul, mul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext j
    rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  ring

theorem triple_sq_bound (T : Array ι β γ) (x : Space ι) (y : Space β) (z : Space γ) :
    ‖triple T x y z‖^2 ≤ ‖square T x x‖ * ‖y‖^2 * ‖z‖^2 := by
  rw [square, rectSquare_apply, symProduct_self, mul_comm _ (‖y‖^2), mul_assoc]
  refine (dot_bound _ _).trans ?_
  have he := vector_sharp (matrix T x) (readVec z)
  rw [write_read] at he
  rw [EuclideanSpace.norm_sq_eq y]
  exact mul_le_mul_of_nonneg_left he (by positivity)

variable {T : Array ι β γ}


theorem Flat.vector (h : Flat T) (x : Space ι) (z : Space γ) :
    ∑ i, ‖(matrix T x *ᵥ readVec z) i‖^2 ≤ ‖x‖^2 * ‖z‖^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.small x) (sq_nonneg ‖z‖))
  rw [sum_mul,EuclideanSpace.norm_sq_eq z]
  exact sum_le_sum fun i _ => dot_bound (matrix T x i) (readVec z)

theorem Flat.bound (h : Flat T) (x : Space ι) (y : Space β) (z : Space γ) :
    ‖triple T x y z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,mul_pow]
  refine (dot_bound _ _).trans ?_
  rw [mul_comm (‖x‖^2),mul_assoc,EuclideanSpace.norm_sq_eq y]
  exact mul_le_mul_of_nonneg_left (h.vector x z) (by positivity)

theorem Flat.sharp (h : Flat T) (x : Space ι) (y : Space β) (z : Space γ)
    {u : ℝ} (hu : 0 ≤ u) (hx : ‖x‖ ≤ u ∨ ‖square T x x‖ ≤ u^2) :
    ‖triple T x y z‖ ≤ u * ‖y‖ * ‖z‖ := by
  rcases hx with hx | hx
  · exact (h.bound x y z).trans (by gcongr)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,mul_pow]
  exact (triple_sq_bound T x y z).trans (by gcongr)

end Slices

end

end SteinerMatchings
