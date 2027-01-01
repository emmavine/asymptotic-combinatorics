module

public import BlockLaws.Expansion.Packets
public import Mathlib.Algebra.Order.Star.Real

/-!
# Error in the complex exponent

The imaginary part is recovered by real polarization. Its control uses
the form estimate at the sum of the two arguments, so no complex extension
of the matrix-order comparison is required.
-/

@[expose] public section

namespace BlockLaws.Expansion
open Finset Matrix
noncomputable section

variable {n k : ℕ} {ι : Type} [Fintype ι] {r : Colour k → ℝ}
  {F : Fin n → Colour k → ι → ℝ} {M : Matrix ι ι ℝ} {w t : ι → ℝ} {H e : ℝ}

theorem ss_add (r : Colour k → ℝ) (F : Fin n → Colour k → ι → ℝ) (w t : ι → ℝ) :
    ss r F (w + t) = ss r F w + ss r F t + 2 * mixed r F w t := by
  simp only [ss, mixed, avg, add_dotProduct, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun c _ => ?_
  ring

theorem q_add (hm : M.PosDef) (w t : ι → ℝ) :
    Gaussian.q M (w + t) =
      Gaussian.q M w + Gaussian.q M t + 2 * (t ⬝ᵥ M.mulVec w) := by
  have ht : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hm.isHermitian.eq
  have he : w ⬝ᵥ M.mulVec t = t ⬝ᵥ M.mulVec w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]
  simp only [Gaussian.q, mulVec_add, add_dotProduct, dotProduct_add, he]
  ring

theorem q_add_le (hm : M.PosDef) (w t : ι → ℝ) :
    Gaussian.q M (w + t) ≤ 2 * (Gaussian.q M w + Gaussian.q M t) := by
  have hp : 0 ≤ Gaussian.q M (w - t) := by
    simpa only [Gaussian.q, star_trivial] using
      hm.posSemidef.dotProduct_mulVec_nonneg (w - t)
  have he : Gaussian.q M (w + t) + Gaussian.q M (w - t) =
      2 * (Gaussian.q M w + Gaussian.q M t) := by
    simp only [Gaussian.q, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub]
    ring
  linarith

/-- The diagonal errors and the mixed error are controlled simultaneously. -/
theorem residual_bound (hm : M.PosDef) (he : 0 ≤ e)
    (hc : ∀ x, |ss r F x - Gaussian.q M x| ≤ e * Gaussian.q M x)
    (hw : Gaussian.q M w ≤ H ^ 2) (ht : Gaussian.q M t ≤ H ^ 2) :
    ‖residual M r F w t‖ ≤ 4 * (e * H ^ 2) := by
  let a := ((ss r F w - ss r F t) - (Gaussian.q M w - Gaussian.q M t)) / 2
  let b := mixed r F w t - (t ⬝ᵥ M.mulVec w)
  have hu := abs_le.mp ((hc w).trans (mul_le_mul_of_nonneg_left hw he))
  have hv := abs_le.mp ((hc t).trans (mul_le_mul_of_nonneg_left ht he))
  have ha : |a| ≤ e * H ^ 2 := by
    unfold a
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have hs : Gaussian.q M (w + t) ≤ 4 * H ^ 2 := by linarith [q_add_le hm w t]
  have ht' := (hc (w + t)).trans (mul_le_mul_of_nonneg_left hs he)
  rw [ss_add, q_add hm] at ht'
  have hb : |b| ≤ 3 * (e * H ^ 2) := by
    unfold b
    rw [abs_le] at ht' ⊢
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, ht'.1, ht'.2]
  have hd : residual M r F w t = (a : ℂ) + (b : ℂ) * Complex.I := by
    rw [residual, quadratic_sum]
    unfold a b
    push_cast
    ring
  rw [hd]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

end
end BlockLaws.Expansion
