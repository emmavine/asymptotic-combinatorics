module

public import BlockLaws.Gaussian.Statement
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order

/-!
# Reduction of a positive definite quadratic form to a sum of squares

Only the real matrix identities and the absolute Jacobian are needed downstream.
-/

@[expose] public section

namespace BlockLaws.Gaussian
open Matrix
open scoped MatrixOrder
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The factor maps the given ellipsoid to a Euclidean ball. -/
theorem exists_factor (hA : A.PosDef) :
    ∃ B : Matrix ι ι ℝ, B.det ≠ 0 ∧ |B.det| = Real.sqrt A.det ∧
      ∀ x, q A x = ∑ i, (B.mulVec x i) ^ 2 := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB
  have hd : A.det = B.det ^ 2 := by
    rw [hB, det_mul, det_transpose, sq]
  have hs : |B.det| = Real.sqrt A.det := by
    rw [hd, Real.sqrt_sq_eq_abs]
  have hn : B.det ≠ 0 := by
    apply abs_pos.mp
    rw [hs]
    exact Real.sqrt_pos.mpr hA.det_pos
  refine ⟨B, hn, hs, fun x => ?_⟩
  rw [hB, q, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, sq]

end
end BlockLaws.Gaussian
