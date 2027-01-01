module

public import BlockLaws.Expansion.Statement
public import Mathlib.Algebra.Order.Star.Real

/-!
# Reduction to a corrected product and an exponent error

The Gaussian factor is kept outside the absolute estimates throughout.
-/

@[expose] public section

namespace BlockLaws.Expansion
open Finset Matrix
noncomputable section

theorem exp_le_three {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : Real.exp x ≤ 3 := by
  have ha : |x| ≤ 1 := (abs_of_nonneg hx).trans_le hu
  have hd := Real.abs_exp_sub_one_le ha
  linarith [(le_abs_self (Real.exp x - 1))]

theorem norm_exp_le_three {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.exp z‖ ≤ 3 :=
  (Complex.norm_exp_le_exp_norm z).trans (exp_le_three (norm_nonneg _) hz)

/-- The final numerical estimate, with the exponent error and the product
error separated. -/
theorem combine {μ : ℝ} {d P : ℂ} (hs : 512 * μ ≤ 1)
    (hd : ‖d‖ ≤ 4 * μ) (hp : ‖P - 1‖ ≤ 168 * μ) :
    ‖Complex.exp d * P - 1‖ ≤ 512 * μ := by
  have h1 : ‖d‖ ≤ 1 := by linarith
  have h2 := norm_exp_le_three h1
  have h3 := Complex.norm_exp_sub_one_le h1
  rw [show Complex.exp d * P - 1 =
    Complex.exp d * (P - 1) + (Complex.exp d - 1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have hm := mul_le_mul h2 hp (norm_nonneg _) (by norm_num)
  linarith

variable {n k : ℕ} {ι : Type} [Fintype ι] {r : Colour k → ℝ}
  {F : Fin n → Colour k → ι → ℝ} {M : Matrix ι ι ℝ} {w t : ι → ℝ}

/-- The corrected factors multiply to the original transform with the sum of
the quadratic terms removed. -/
theorem corrected_product (r : Colour k → ℝ) (F : Fin n → Colour k → ι → ℝ)
    (w t : ι → ℝ) :
    (∏ z, corrected r (packet F w t z)) =
      Complex.exp (-(∑ z, quadratic r (packet F w t z))) * Transform.raw r F w t := by
  simp only [corrected, Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.sum_neg_distrib]
  rfl

/-- No logarithm or division by an averaged factor is needed. -/
theorem kernel_identity (M : Matrix ι ι ℝ) (r : Colour k → ℝ)
    (F : Fin n → Colour k → ι → ℝ) (w t : ι → ℝ) :
    Transform.kernel M r F w t = (Real.exp (-Gaussian.q M t / 2) : ℂ) *
      (Complex.exp (residual M r F w t) * ∏ z, corrected r (packet F w t z)) := by
  rw [corrected_product, Transform.kernel, Complex.ofReal_exp, ← mul_assoc, ← mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  unfold residual
  push_cast
  ring

/-- It suffices to control the two normalized errors. -/
theorem estimate_of_parts {e H : ℝ} (hs : 512 * e * H ^ 2 ≤ 1)
    (hd : ‖residual M r F w t‖ ≤ 4 * (e * H ^ 2))
    (hp : ‖(∏ z, corrected r (packet F w t z)) - 1‖ ≤ 168 * (e * H ^ 2)) :
    ‖Transform.kernel M r F w t - (Real.exp (-Gaussian.q M t / 2) : ℂ)‖ ≤
      512 * e * H ^ 2 * Real.exp (-Gaussian.q M t / 2) := by
  rw [kernel_identity, ← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_comm _ (Real.exp _), mul_assoc 512]
  rw [mul_assoc] at hs
  exact mul_le_mul_of_nonneg_left (combine hs hd hp) (Real.exp_pos _).le

end
end BlockLaws.Expansion
