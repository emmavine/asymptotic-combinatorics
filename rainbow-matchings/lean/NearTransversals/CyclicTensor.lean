module

public import NearTransversals.Polarization

@[expose] public section

/-!
# Cyclic tensors with contractive flattenings

The three parts of a tripartite problem can be put in a single index
type by cyclically repeating each coefficient on disjoint blocks.
-/

namespace NearTransversals.Prox

open Matrix Complex Finset
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

abbrev Tensor (ι : Type*) := ι → ι → ι → ℂ

variable {ι : Type*} [Fintype ι]

def slice (T : Tensor ι) : Space ι →ₗ[ℝ] Matrix ι ι ℂ where
  toFun x := Matrix.of fun j k => ∑ i, T i j k * x i
  map_add' x y := by
    ext j k
    simp [mul_add, sum_add_distrib]
  map_smul' t x := by
    ext j k
    simp [mul_left_comm, smul_sum]

theorem slice_apply (T : Tensor ι) (x : Space ι) (j k : ι) :
    slice T x j k = ∑ i, T i j k * x i := rfl

structure Contractive (T : Tensor ι) : Prop where
  cyclic : ∀ i j k, T i j k = T j k i
  small : ∀ x, ‖pack (slice T x)‖ ≤ ‖x‖

variable {T : Tensor ι}

theorem Contractive.sq (h : Contractive T) (x : Space ι) :
    ‖pack (slice T x)‖^2 ≤ ‖x‖^2 := pow_le_pow_left₀ (norm_nonneg _) (h.small x) 2

theorem Contractive.sum (h : Contractive T) (v : ι → ℂ) :
    ∑ i, ∑ j, ‖∑ k, T k i j * v k‖^2 ≤ ∑ k, ‖v k‖^2 := by
  have he := h.sq (writeVec v)
  rw [pack_sq, EuclideanSpace.norm_sq_eq] at he
  exact he

variable [DecidableEq ι]

theorem slice_axis (T : Tensor ι) (i : ι) (c : ℂ) (j k : ι) :
    slice T (axis i c) j k = T i j k * c := by
  rw [slice_apply, sum_eq_single i]
  · simp [axis]
  · intro l _ hl
    simp [axis, Pi.single_eq_of_ne hl]
  · simp

theorem Contractive.columns (h : Contractive T) (A : Matrix ι ι ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    ∑ i, ‖pack (Aᴴ * slice T (axis i c))‖^2 ≤ ‖pack A‖^2 := by
  simp only [pack_sq, Matrix.mul_apply, conjTranspose_apply, slice_axis, Complex.star_def]
  rw [sum_comm, sum_comm (f := fun i j => ‖A i j‖^2)]
  apply sum_le_sum
  intro j _
  rw [sum_comm]
  have hs := h.sum (fun l => c * conj (A l j))
  simp only [norm_mul, hc, one_mul, norm_conj] at hs
  refine le_trans (le_of_eq ?_) hs
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  congr 2
  apply sum_congr rfl
  intro l _
  rw [h.cyclic i l k]
  ring

theorem Contractive.rows (h : Contractive T) (A : Matrix ι ι ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    ∑ i, ‖pack (slice T (axis i c) * Aᴴ)‖^2 ≤ ‖pack A‖^2 := by
  simp only [pack_sq, Matrix.mul_apply, conjTranspose_apply, slice_axis, Complex.star_def]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  have hs := h.sum (fun l => c * conj (A k l))
  simp only [norm_mul, hc, one_mul, norm_conj] at hs
  refine le_trans (le_of_eq ?_) hs
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 2
  apply sum_congr rfl
  intro l _
  rw [← h.cyclic l i j]
  ring

def quadratic (T : Tensor ι) := matrixSquare (slice T)

theorem positive_quadratic (T : Tensor ι) : PositiveSquare (quadratic T) :=
  matrixSquare_positive _

theorem Contractive.one_trace (h : Contractive T) (x : Space ι)
    {c : ℂ} (hc : ‖c‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    ∑ i, ⟪axis i c, fderiv ℝ (cubic (quadratic T) a) x (axis i c)⟫ ≤ 3*a*‖x‖^2 := by
  simp only [(positive_quadratic T).hessian]
  simp only [quadratic, matrixSquare_apply,
    polar_self, pack_product, ← mul_sum, sum_add_distrib]
  have hp : ∑ i, ‖polar (slice T x) (slice T (axis i c))‖^2 ≤ ‖x‖^2 :=
    (sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (polar_bound _ _) 2).trans
      ((h.columns _ hc).trans (h.sq x))
  have hr := (h.rows _ hc).trans (h.sq x)
  rw [mul_comm 3 a, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  linarith

theorem Contractive.trace (h : Contractive T) {a : ℝ} (ha : 0 ≤ a) (x : Space ι) :
    realTraceAt (cubic (quadratic T) a) x ≤ 6*a*‖x‖^2 := by
  rw [realTraceAt, sum_add_distrib]
  linarith [h.one_trace x (norm_one (α := ℂ)) ha, h.one_trace x norm_I ha]

end

end NearTransversals.Prox
