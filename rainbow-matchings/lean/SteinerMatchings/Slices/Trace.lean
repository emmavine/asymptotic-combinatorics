module

public import SteinerMatchings.Slices.Polarization

@[expose] public section

/-! The three flattenings bound the real trace. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox Matrix Complex
open scoped RealInnerProductSpace

namespace Slices

abbrev Array (ι β γ : Type*) := ι → β → γ → ℂ

variable {ι β γ : Type*} [Fintype ι] [Fintype β] [Fintype γ]

def matrix (T : Array ι β γ) : Space ι →ₗ[ℝ] Matrix β γ ℂ where
  toFun x := Matrix.of fun j k => ∑ i, T i j k * x i
  map_add' x y := by
    ext j k
    simp [mul_add, sum_add_distrib]
  map_smul' t x := by
    ext j k
    simp [mul_left_comm, smul_sum]

theorem matrix_apply (T : Array ι β γ) (x : Space ι) (j : β) (k : γ) :
    matrix T x j k = ∑ i, T i j k * x i := rfl

structure Flat (T : Array ι β γ) : Prop where
  first : ∀ v : ι → ℂ, ∑ j, ∑ k, ‖∑ i, T i j k * v i‖^2 ≤ ∑ i, ‖v i‖^2
  second : ∀ v : β → ℂ, ∑ k, ∑ i, ‖∑ j, T i j k * v j‖^2 ≤ ∑ j, ‖v j‖^2
  third : ∀ v : γ → ℂ, ∑ i, ∑ j, ‖∑ k, T i j k * v k‖^2 ≤ ∑ k, ‖v k‖^2

variable {T : Array ι β γ}

theorem Flat.small (h : Flat T) (x : Space ι) :
    ∑ j, ∑ k, ‖matrix T x j k‖^2 ≤ ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact h.first _

variable [DecidableEq ι]

theorem matrix_axis (T : Array ι β γ) (i : ι) (c : ℂ) (j : β) (k : γ) :
    matrix T (axis i c) j k = T i j k * c := by
  rw [matrix_apply, sum_eq_single i]
  · simp [axis]
  · intro l _ hl
    simp [axis, Pi.single_eq_of_ne hl]
  · simp

theorem Flat.columns (h : Flat T) (A : Matrix β γ ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    ∑ i, ‖pack (Aᴴ * matrix T (axis i c))‖^2 ≤ ∑ j, ∑ k, ‖A j k‖^2 := by
  simp only [pack_sq, Matrix.mul_apply, conjTranspose_apply, matrix_axis, Complex.star_def]
  rw [sum_comm, sum_comm (f := fun i j => ‖A i j‖^2)]
  apply sum_le_sum
  intro j _
  rw [sum_comm]
  have hs := h.second (fun l => c * conj (A l j))
  simp only [norm_mul, hc, one_mul, norm_conj] at hs
  refine le_trans (le_of_eq ?_) hs
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  congr 2
  apply sum_congr rfl
  intro l _
  ring

theorem Flat.rows (h : Flat T) (A : Matrix β γ ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    ∑ i, ‖pack (matrix T (axis i c) * Aᴴ)‖^2 ≤ ∑ j, ∑ k, ‖A j k‖^2 := by
  simp only [pack_sq, Matrix.mul_apply, conjTranspose_apply, matrix_axis, Complex.star_def]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  have hs := h.third (fun l => c * conj (A k l))
  simp only [norm_mul, hc, one_mul, norm_conj] at hs
  refine le_trans (le_of_eq ?_) hs
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 2
  apply sum_congr rfl
  intro l _
  ring

def square (T : Array ι β γ) := rectSquare (matrix T)

theorem positive_square (T : Array ι β γ) : PositiveSquare (square T) :=
  rectSquare_positive _

theorem Flat.one_trace (h : Flat T) (x : Space ι)
    {c : ℂ} (hc : ‖c‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    ∑ i, ⟪axis i c, fderiv ℝ (cubic (square T) a) x (axis i c)⟫ ≤ 3*a*‖x‖^2 := by
  simp only [(positive_square T).hessian]
  simp only [square, rectSquare_apply,
    symProduct_self, gram_inner, ← mul_sum, sum_add_distrib]
  have hp : ∑ i, ‖symProduct (matrix T x) (matrix T (axis i c))‖^2 ≤ ‖x‖^2 :=
    (sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (symProduct_bound _ _) 2).trans
      ((h.columns _ hc).trans (h.small x))
  have hr := (h.rows _ hc).trans (h.small x)
  rw [mul_comm 3 a, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  linarith

theorem Flat.trace (h : Flat T) {a : ℝ} (ha : 0 ≤ a) (x : Space ι) :
    realTraceAt (cubic (square T) a) x ≤ 6*a*‖x‖^2 := by
  rw [realTraceAt, sum_add_distrib]
  linarith [h.one_trace x (norm_one (α := ℂ)) ha, h.one_trace x norm_I ha]


theorem Flat.control (h : Flat T) : Localization.Control (square T) :=
  ⟨positive_square _,fun {a} ha x => h.trace ha x⟩

end Slices

end

end SteinerMatchings
