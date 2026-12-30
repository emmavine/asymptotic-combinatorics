module

public import NearTransversals.CyclicTensor

@[expose] public section

/-! Two estimates for a trilinear form, one with a small argument. -/

namespace NearTransversals.Prox

open Matrix Complex Finset
open scoped ComplexConjugate ComplexInnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem dot_bound (x y : ι → ℂ) :
    ‖x ⬝ᵥ y‖^2 ≤ (∑ i, ‖x i‖^2) * ∑ i, ‖y i‖^2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simpa only [norm_mul] using sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖)

theorem mv_bound (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    ∑ i, ‖(A *ᵥ z) i‖^2 ≤ ‖pack A‖^2 * ∑ j, ‖z j‖^2 := by
  rw [pack_sq, sum_mul]
  exact sum_le_sum fun i _ => dot_bound (A i) z

theorem form_bound (A : Matrix ι ι ℂ) (y z : ι → ℂ) :
    ‖y ⬝ᵥ A *ᵥ z‖ ≤ ‖pack A‖ * ‖writeVec y‖ * ‖writeVec z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, mul_pow,
    EuclideanSpace.norm_sq_eq (writeVec y), EuclideanSpace.norm_sq_eq (writeVec z)]
  refine (dot_bound _ _).trans ?_
  rw [mul_comm (‖pack A‖^2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mv_bound A z) (by positivity)

theorem dot_self (z : ι → ℂ) : ‖star z ⬝ᵥ z‖ = ∑ i, ‖z i‖^2 := by
  rw [dotProduct_comm]
  change ‖⟪writeVec z,writeVec z⟫‖ = _
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  rfl

theorem mv_sharp (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    ∑ i, ‖(A *ᵥ z) i‖^2 ≤ ‖pack (Aᴴ * A)‖ * ‖writeVec z‖^2 := by
  have he : ‖writeVec (star z)‖ = ‖writeVec z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp
  rw [← dot_self, Matrix.star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  simpa only [he, sq, mul_assoc] using form_bound (Aᴴ * A) (star z) z

def tri (T : Tensor ι) (x y z : Space ι) : ℂ :=
  readVec y ⬝ᵥ (slice T x) *ᵥ readVec z

theorem tri_sum (T : Tensor ι) (x y z : Space ι) :
    tri T x y z = ∑ i, ∑ j, ∑ k, T i j k * x i * y j * z k := by
  simp only [tri, dotProduct, Matrix.mulVec, readVec_apply, slice_apply, sum_mul, mul_sum]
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

theorem tri_sq_bound (T : Tensor ι) (x y z : Space ι) :
    ‖tri T x y z‖^2 ≤ ‖quadratic T x x‖ * ‖y‖^2 * ‖z‖^2 := by
  rw [quadratic, matrixSquare_apply, polar_self, mul_comm _ (‖y‖^2), mul_assoc]
  refine (dot_bound _ _).trans ?_
  have he := mv_sharp (slice T x) (readVec z)
  rw [write_read] at he
  rw [EuclideanSpace.norm_sq_eq y]
  exact mul_le_mul_of_nonneg_left he (by positivity)

variable {T : Tensor ι}

theorem Contractive.tri_bound (h : Contractive T) (x y z : Space ι) :
    ‖tri T x y z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖ := by
  refine (form_bound (slice T x) (readVec y) (readVec z)).trans ?_
  rw [write_read, write_read]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.small _) (norm_nonneg _))
    (norm_nonneg _)

theorem Contractive.rotate (h : Contractive T) (x y z : Space ι) :
    tri T x y z = tri T y z x := by
  rw [tri_sum, tri_sum]
  conv_lhs =>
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
  rw [h.cyclic i j k]
  ring

theorem tri_sub (T : Tensor ι) (x x' y z : Space ι) :
    tri T (x-x') y z = tri T x y z - tri T x' y z := by
  rw [tri, tri, tri, map_sub, Matrix.sub_mulVec, dotProduct_sub]

theorem Contractive.telescope (h : Contractive T) (x y : Space ι) :
    tri T x x x - tri T y y y =
      tri T (x-y) x x + tri T (x-y) x y + tri T (x-y) y y := by
  simp only [tri_sub]
  rw [h.rotate y x x, h.rotate y x y]
  abel

end

end NearTransversals.Prox
