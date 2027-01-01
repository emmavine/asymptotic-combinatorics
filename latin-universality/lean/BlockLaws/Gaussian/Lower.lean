module

public import BlockLaws.Gaussian.Statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Perm

/-!
# An elementary lower bound for the normalized Gaussian mass

The coarse Leibniz estimate only costs a factor growing polynomially with
dimension in each coordinate. It also applies when the dimension is zero.
-/

@[expose] public section

namespace BlockLaws.Gaussian
open Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {M : ℝ}

/-- The absolute determinant is bounded by the number of permutations times
the largest possible absolute value of a Leibniz summand. -/
theorem abs_det_le (hM : 0 ≤ M) (hentry : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ (((Fintype.card ι : ℝ) + 1) * M) ^ Fintype.card ι := by
  have hs (σ : Equiv.Perm ι) : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hc : ((Fintype.card ι).factorial : ℝ) ≤
      ((Fintype.card ι : ℝ) + 1) ^ Fintype.card ι := by
    calc
      _ ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι := by
        exact_mod_cast Nat.factorial_le_pow (Fintype.card ι)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, M ^ Fintype.card ι := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [abs_mul, hs, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _i : ι, M := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun i _ => hentry (σ i) i)
        _ = _ := by simp
    _ = ((Fintype.card ι).factorial : ℝ) * M ^ Fintype.card ι := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hc (pow_nonneg hM _)

/-- The normalized main term cannot be smaller than an explicit reciprocal power. -/
theorem normal_lower (hA : A.PosDef) (hM : 1 ≤ M) (hentry : ∀ i j, |A i j| ≤ M) :
    (((2 * Real.pi) * ((Fintype.card ι : ℝ) + 1) * M) ^ Fintype.card ι)⁻¹ ≤
      normal A / (2 * Real.pi) ^ Fintype.card ι := by
  let D := ((Fintype.card ι : ℝ) + 1) * M
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by simp) hM
  have hd : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr hA.det_pos
  have hs : Real.sqrt A.det ≤ D ^ Fintype.card ι := by
    have hu : A.det ≤ D ^ Fintype.card ι :=
      (le_abs_self _).trans (abs_det_le (zero_le_one.trans hM) hentry)
    exact (Real.sqrt_le_sqrt hu).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ hD)))
  have hp : 1 ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hr : 1 / D ^ Fintype.card ι ≤ normal A :=
    (one_div_le_one_div_of_le hd hs).trans
      (div_le_div_of_nonneg_right (one_le_pow₀ hp) hd.le)
  have hc := div_le_div_of_nonneg_right hr (show 0 ≤ (2 * Real.pi) ^ Fintype.card ι by positivity)
  rw [div_div, one_div, ← mul_pow, mul_comm D] at hc
  simpa only [D, mul_assoc] using hc

end
end BlockLaws.Gaussian
