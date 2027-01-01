module

public import BlockLaws.Tilt.Skeleton
public import BlockLaws.Covariance.Joint

/-!
# Solving the raw tilt equation

The block scale in the matrix is n squared, while the centered input to
the inverse is divided by n. The tilt itself carries the other factor of n.
-/

@[expose] public section

namespace BlockLaws.Tilt
open Matrix
noncomputable section

variable {n D i j k : ℕ} {A : Array3 n D} {s : Sizes i} {t : Sizes j} {u : Sizes k}

/-- The chosen tilt maps to the unscaled centered target, including the zero margin. -/
theorem solve (hn : 0 < n) (hb : (V A s t u).PosDef) (l : Mark D)
    (x : Block D i j k → ℤ) :
    (joint n (V A s t u) (prob n u)).mulVec (rawTilt A l s t u x) =
    rawTarget n l s t u x := by
  have hw : rawTilt A l s t u x ∘ Sum.inl =
      (n : ℝ)⁻¹ • (V A s t u)⁻¹.mulVec (deltaVec n l s t u x) := by
    funext b
    simp [rawTilt, div_eq_inv_mul]
  have hw' : rawTilt A l s t u x ∘ Sum.inr = (0 : Fin k → ℝ) := rfl
  have hi := Matrix.mul_nonsing_inv (V A s t u) (isUnit_iff_ne_zero.mpr hb.det_pos.ne')
  rw [joint, fromBlocks_mulVec, hw, hw', zero_mulVec, add_zero, zero_mulVec, mulVec_zero,
    add_zero, smul_mulVec, mulVec_smul, mulVec_mulVec, hi, one_mulVec]
  funext b
  rcases b with b | b
  · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, rawTarget, deltaVec]
    field_simp
  · rfl

/-- This dot product identity is purely algebraic, including the singular case. -/
theorem dot_identity (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j)
    (u : Sizes k) (x : Block D i j k → ℤ) :
    rawTilt A l s t u x ⬝ᵥ rawTarget n l s t u x = radiusSq A l s t u x := by
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [rawTilt, rawTarget, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero, radiusSq, dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold deltaVec
  ring

theorem raw_q (hn : 0 < n) (hb : (V A s t u).PosDef) (l : Mark D)
    (x : Block D i j k → ℤ) :
    Gaussian.q (joint n (V A s t u) (prob n u)) (rawTilt A l s t u x) =
    radiusSq A l s t u x := by
  rw [Gaussian.q, solve hn hb, dot_identity]

theorem raw_dot (hn : 0 < n) (hb : (V A s t u).PosDef) (l : Mark D)
    (x : Block D i j k → ℤ) :
    rawTilt A l s t u x ⬝ᵥ rawTarget n l s t u x = radiusSq A l s t u x := by
  simpa only [Gaussian.q, solve hn hb] using raw_q hn hb l x

theorem radius_nonneg (hn : 0 < n) (hb : (V A s t u).PosDef) (l : Mark D)
    (x : Block D i j k → ℤ) : 0 ≤ radiusSq A l s t u x := by
  rw [← raw_q hn hb, Covariance.joint_q]
  have he : Covariance.form (cov (prob n u))
      (fun b => rawTilt A l s t u x (.inr b)) = 0 := by
    simp [Covariance.form, rawTilt]
  rw [he, mul_zero, add_zero]
  exact mul_nonneg (sq_nonneg _) (Covariance.form_nonneg hb _)

end
end BlockLaws.Tilt
