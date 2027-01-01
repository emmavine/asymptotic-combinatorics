module

public import BlockLaws.Tilt.Statement
public import Mathlib.Algebra.Order.Star.Real

/-!
# Algebra of tilting

The linear equation fixes the quadratic cost and the mixed term in the
exponent. Scaling the solution yields the boundary tilt used for tails.
-/

@[expose] public section

namespace BlockLaws.Tilt
open Matrix
noncomputable section

variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ} {w y : ι → ℝ}

theorem q_smul (M : Matrix ι ι ℝ) (a : ℝ) (x : ι → ℝ) :
    Gaussian.q M (a • x) = a ^ 2 * Gaussian.q M x := by
  rw [Gaussian.q, mulVec_smul, smul_dotProduct, dotProduct_smul, Gaussian.q]
  simp only [smul_eq_mul]
  ring

/-- Symmetry cancels the mixed term against the target phase. -/
theorem cross (hm : M.PosDef) (hs : M.mulVec w = y) (t : ι → ℝ) :
    w ⬝ᵥ M.mulVec t = t ⬝ᵥ y := by
  have ht : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hm.isHermitian.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, ht, hs, dotProduct_comm]

/-- Shorten the linear solution to any smaller nonnegative radius. -/
theorem truncate (hs : M.mulVec w = y) {a : ℝ}
    (ha : 0 ≤ a) (hlt : a ^ 2 < Gaussian.q M w) :
    ∃ v, Gaussian.q M v = a ^ 2 ∧ a ^ 2 ≤ v ⬝ᵥ y := by
  let R := Real.sqrt (Gaussian.q M w)
  have hp := (sq_nonneg _).trans_lt hlt
  have hr : 0 < R := Real.sqrt_pos.mpr hp
  have he : R ^ 2 = Gaussian.q M w := Real.sq_sqrt hp.le
  have hl : a ≤ R := (sq_le_sq₀ ha hr.le).mp (hlt.le.trans_eq he.symm)
  refine ⟨(a / R) • w, ?_, ?_⟩
  · rw [q_smul, ← he]
    field_simp
  · have hd : w ⬝ᵥ y = R ^ 2 := by rw [he, Gaussian.q, hs]
    rw [smul_dotProduct, hd, smul_eq_mul]
    calc
      _ = a * a := sq _
      _ ≤ a * R := mul_le_mul_of_nonneg_left hl ha
      _ = _ := by field_simp

variable {n D i j k : ℕ} {A : Array3 n D} {l : Mark D}
  {s : Sizes i} {t : Sizes j} {u : Sizes k} {x : Block D i j k → ℤ}

/-- The linear solution and dot product determine the cost of the raw tilt. -/
theorem identities_of_parts
    (hs : (joint n (V A s t u) (prob n u)).mulVec (rawTilt A l s t u x) =
      rawTarget n l s t u x)
    (hd : rawTilt A l s t u x ⬝ᵥ rawTarget n l s t u x = radiusSq A l s t u x)
    (hr : 0 ≤ radiusSq A l s t u x)
    (hq : Real.exp (-radiusSq A l s t u x / 2) *
      base (joint n (V A s t u) (prob n u)) / base ((n : ℝ) • marginCov (prob n u)) =
      reference A l s t u x) : Identities A l s t u x :=
  ⟨hs, by rw [Gaussian.q, hs, hd], hd, hr, hq⟩

end
end BlockLaws.Tilt
