module

public import BlockLaws.Tilt.Quotient
public import BlockLaws.Gaussian.Mass
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Upper estimates for normalized Gaussian masses

Comparison with the identity kernel uses the original Lebesgue measure.
A coordinate bound on the unit ellipsoid suffices in the model.
-/

@[expose] public section

namespace BlockLaws.Tilt
open Matrix MeasureTheory
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

/-- If the quadratic form dominates the coordinate energy, its normalized
Gaussian mass is at most one. -/
theorem base_le_one (ha : S.PosDef) (hQ : ∀ x, Covariance.energy x ≤ Gaussian.q S x) :
    base S ≤ 1 := by
  have hi : (1 : Matrix ι ι ℝ).PosDef := PosDef.one
  have he (x : ι → ℝ) : Gaussian.q 1 x = Covariance.energy x := by
    simp [Gaussian.q, dotProduct, Covariance.energy, sq]
  have hN : Gaussian.normal S ≤ Gaussian.normal (1 : Matrix ι ι ℝ) := by
    rw [← Gaussian.integral_gaussian_eq ha, ← Gaussian.integral_gaussian_eq hi]
    apply integral_mono (Gaussian.kernelData ha).integrable (Gaussian.kernelData hi).integrable
    intro x
    rw [Real.exp_le_exp, he]
    linarith [hQ x]
  have hp : Real.sqrt (2 * Real.pi) ≤ 2 * Real.pi :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by linarith [Real.pi_gt_three]))
  rw [base, div_le_one (by positivity)]
  apply hN.trans
  simpa only [Gaussian.normal, det_one, Real.sqrt_one, div_one] using
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hp (Fintype.card ι)

/-- Extend a coordinate estimate on the unit ellipsoid by homogeneity. -/
theorem base_le_of_unit_bound (ha : S.PosDef) {c : ℝ}
    (hc : ∀ x, Gaussian.q S x ≤ (1 : ℝ) ^ 2 → ∀ i, |x i| ≤ c)
    (hd : (Fintype.card ι : ℝ) * c ^ 2 ≤ 1) : base S ≤ 1 := by
  apply base_le_one ha
  intro x
  by_cases hx : x = 0
  · simp [hx, Gaussian.q, Covariance.energy]
  have hp : 0 < Gaussian.q S x := by
    rw [Covariance.q_eq_form]
    exact Covariance.form_pos ha hx
  let R := Real.sqrt (Gaussian.q S x)
  have hr : 0 < R := Real.sqrt_pos.mpr hp
  have he : R ^ 2 = Gaussian.q S x := Real.sq_sqrt hp.le
  have hq : Gaussian.q S (R⁻¹ • x) ≤ (1 : ℝ) ^ 2 := by
    rw [q_smul, ← he, inv_pow, inv_mul_cancel₀ (by positivity), one_pow]
  have hu (i : ι) : |x i| ≤ c * R := by
    apply (div_le_iff₀ hr).mp
    have hh := hc _ hq i
    simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr,
      div_eq_inv_mul] using hh
  calc
    Covariance.energy x ≤ ∑ _i : ι, (c * R) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu i) _
    _ = (Fintype.card ι : ℝ) * c ^ 2 * Gaussian.q S x := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_pow, he, mul_assoc]
    _ ≤ _ := mul_le_of_le_one_left hp.le hd

private theorem dimension_bound {n : ℕ} (hn : 0 < n) {d b : ℝ}
    (hd : d * b ^ 2 ≤ (n : ℝ)) : d * (b / Real.sqrt n) ^ 2 ≤ 1 := by
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_div_assoc, div_le_one (by positivity)]
  exact hd

variable {n D i j k : ℕ} {A : Array3 n D} {p : Colour i → ℝ}
  {q : Colour j → ℝ} {r : Colour k → ℝ} {h K : ℝ}

theorem joint_base_le_one (hn : 0 < n) (hh : 1 ≤ h) (hk : 1 ≤ K)
    (b : Covariance.Bounds A p q r h K)
    (hd : (Fintype.card (Coord D i j k) : ℝ) * (K * h ^ 3) ^ 2 ≤ n) :
    base (joint n (covariance A p q r) r) ≤ 1 := by
  have hp := zero_lt_one.trans_le hh
  have hK := zero_lt_one.trans_le hk
  apply base_le_of_unit_bound b.joint_pos _ (dimension_bound hn hd)
  intro x hx a
  rcases a with a | a
  · have hs : Real.sqrt n ≤ n :=
      Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn))
    have hu := b.block_coord le_rfl x hx a
    rw [mul_one] at hu
    exact hu.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hs)
  · have hu := b.margin_coord le_rfl x hx a
    have hl : h ≤ h ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hh (show 1 ≤ 3 by decide)
    rw [mul_one] at hu
    exact hu.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl hK.le) (Real.sqrt_nonneg _))

theorem margin_base_le_one (hn : 0 < n) (hh : 1 ≤ h) (hk : 1 ≤ K)
    (b : Covariance.Bounds A p q r h K)
    (hd : (k : ℝ) * (K * h) ^ 2 ≤ n) :
    base ((n : ℝ) • marginCov r) ≤ 1 := by
  apply base_le_of_unit_bound b.scaled_margin_pos (c := K * h / Real.sqrt n)
  · intro x hx a
    simpa only [mul_one] using b.single_coord le_rfl x hx a
  · rw [Fintype.card_fin]
    exact dimension_bound hn hd

end
end BlockLaws.Tilt
