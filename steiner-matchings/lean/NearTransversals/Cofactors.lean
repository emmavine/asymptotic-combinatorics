module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Determinant algebra for the real-variable contour argument

The function A stores the columns of the Jacobian. Thus its matrix
representation in the row convention is the transpose of the Jacobian.
Neither identity assumes that the Jacobian is invertible.
-/

namespace NearTransversals.Contour

open Finset Function Matrix
open scoped Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Vec (ι : Type*) := ι → ℂ
abbrev Columns (ι : Type*) := ι → Vec ι

/-- Determinant on a tuple of columns, packaged for real differentiation. -/
def detMap : ContinuousMultilinearMap ℂ (fun _ : ι => Vec ι) ℂ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := by
    change Continuous (fun A : Columns ι => (Matrix.of A).det)
    apply Continuous.matrix_det
    exact continuous_id

theorem detMap_apply (A : Columns ι) :
    detMap A = (Matrix.of A).det := rfl

/-- The determinant of the matrix with one column replaced. -/
def minorFlux (A : Columns ι) (v : Vec ι) (i : ι) : ℂ :=
  detMap (update A i v)

theorem cramer_vector (A : Columns ι) (v : Vec ι) :
    ∑ i, minorFlux A v i • A i = detMap A • v := by
  let M := (Matrix.of A)ᵀ
  have he (i : ι) : minorFlux A v i = Matrix.cramer M v i := by
    rw [Matrix.cramer_apply, ← Matrix.det_transpose, Matrix.updateCol_transpose]
    simp only [M, Matrix.transpose_transpose]
    rfl
  have h := Matrix.mulVec_cramer M v
  rw [show M.det = detMap A by rw [detMap_apply, show M = (Matrix.of A)ᵀ from rfl,
    Matrix.det_transpose]] at h
  rw [← h]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he, Matrix.mulVec, dotProduct, M,
    Matrix.transpose_apply, Matrix.of_apply, mul_comm]

/-- Chain rule terms in which the holomorphic factor is differentiated. -/
theorem cramer_chain (A : Columns ι) (v : Vec ι) (L : Vec ι →L[ℂ] ℂ) :
    ∑ i, L (A i) * minorFlux A v i = L v * detMap A := by
  have h := congrArg L (cramer_vector A v)
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h

/-- Swapping the two differentiated columns changes the sign. -/
theorem swap_updates (A : Columns ι) (v w : Vec ι) {i j : ι} (h : i ≠ j) :
    detMap (update (update A i v) j w) =
      -detMap (update (update A j v) i w) := by
  have he : update (update A i v) j w =
      update (update A j v) i w ∘ Equiv.swap i j := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [h, h.symm]
    by_cases hkj : k = j
    · subst k
      simp [h, h.symm]
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  rw [he]
  exact (Matrix.detRowAlternating (n := ι) (R := ℂ)).map_swap _ h

/-- Cancellation of the off-diagonal second derivatives. -/
theorem mixed_cancel (A : Columns ι) (v : Vec ι) (H : ι → Columns ι)
    (hs : ∀ i j, H i j = H j i) :
    ∑ i, ∑ j, (if j = i then 0 else detMap (update (update A i v) j (H i j))) = 0 := by
  let f (i j : ι) := if j = i then (0 : ℂ) else detMap (update (update A i v) j (H i j))
  change (∑ i, ∑ j, f i j) = 0
  have skew (i j : ι) : f i j + f j i = 0 := by
    by_cases h : i = j
    · subst j
      simp [f]
    simp only [f, if_neg h, if_neg (Ne.symm h)]
    rw [swap_updates A v _ h, hs i j, neg_add_cancel]
  have h : (∑ i, ∑ j, f i j) + (∑ j, ∑ i, f i j) = 0 := by
    simp only [← sum_add_distrib, skew, sum_const_zero]
  rw [sum_comm (f := f)] at h
  have h' : (2 : ℂ) * (∑ i, ∑ j, f i j) = 0 := by
    rw [two_mul, sum_comm (f := f)]
    exact h
  exact (mul_eq_zero.mp h').resolve_left (by norm_num)

/-- If H is the symmetric matrix of spatial second derivatives and T
the mixed time derivatives, the divergence of the minors is the time
derivative of the determinant. -/
theorem cofactor_divergence (A : Columns ι) (v : Vec ι) (H : ι → Columns ι)
    (T : Columns ι) (hs : ∀ i j, H i j = H j i) :
    (∑ i, ∑ j, detMap (update (update A i v) j
      (if j = i then T i else H i j))) =
    ∑ i, detMap (update A i (T i)) := by
  let f (i j : ι) := if j = i then (0 : ℂ) else detMap (update (update A i v) j (H i j))
  have hz : ∑ i, ∑ j, f i j = 0 := mixed_cancel A v H hs
  rw [← add_zero (∑ i, detMap (update A i (T i))), ← hz, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => lhs; rw [← sum_ite_eq' univ i (fun j => detMap (update A j (T j))) |>.trans
    (if_pos (mem_univ i))]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    simp [f, Function.update_idem]
  · simp [f, h]

end

end NearTransversals.Contour
