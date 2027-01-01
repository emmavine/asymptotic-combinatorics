module

public import SpectralFactors.Nibble.Scale

@[expose] public section

/-! Accumulation of the test tolerances over one round. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

variable {d D : ℕ} {a z : ℝ} {k : ℕ}

namespace Scale

variable (q : Scale d D a)

include q

lemma tiny (hz : a ≤ z) (hz' : z ≤ 1) (hk : k ≤ 2) :
    a ^ 80 ≤ step a * err a z * z ^ k := by
  have ha := q.pos
  have hp := q.pos.trans_le hz
  have hz12 := pow_le_pow_of_le_one hp.le hz' (show k ≤ 12 by omega)
  calc
    _ ≤ a ^ 76 := q.pow_le (by decide)
    _ = step a * err a z * z ^ 12 := by unfold step err; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hz12
      (mul_nonneg q.step_pos.le (q.err_pos hz).le)

lemma growth (hz : a ≤ z) (hk : k ≤ 2) :
    (1 + 10 * step a) * (err a z * z ^ k) ≤
      err a (shrink a z) * (shrink a z) ^ k := by
  have hp := q.pos.trans_le hz
  have he := q.err_pos hz
  have hh := q.step_pos
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  calc
    _ ≤ exp (k * -step a - 12 * -step a) * (err a z * z ^ k) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [Real.add_one_le_exp (k * -step a - 12 * -step a),
        mul_le_mul_of_nonneg_right hk' hh.le]
    _ = _ := by
      unfold err shrink
      rw [mul_pow z _ 12, mul_pow z _ k, exp_sub, exp_nat_mul,
        show exp (12 * -step a) = exp (-step a) ^ 12 by
          rw [← exp_nat_mul]; norm_num]
      field_simp

lemma tolerance (hz : a ≤ z) (hz' : z ≤ 1) (hk : k ≤ 2)
    {s F M F' : ℝ} (hs : s ≤ d) (hF : F ≤ d)
    (h₁ : |F - s * z ^ k| ≤ err a z * z ^ k * d)
    (h₂ : |M - F * exp (-step a) ^ k| ≤ F * (4 * step a * err a z + rate D a z))
    (h₃ : |F' - M| ≤ tol d a) :
    |F' - s * shrink a z ^ k| ≤ err a (shrink a z) * shrink a z ^ k * d := by
  have hp := q.pos.trans_le hz
  have he := q.err_pos hz
  have hh := q.step_pos
  have hr := q.rate_pos hz
  have hf : F ≤ 3 / 2 * z ^ k * d := by
    have hu : err a z ≤ 1 / 2 := by linarith [q.err_small hz,q.small]
    linarith [(abs_le.mp h₁).2, mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le k),
      mul_le_mul_of_nonneg_right hu (show 0 ≤ z ^ k * d by positivity)]
  have he₁ : |(F - s * z ^ k) * exp (-step a) ^ k| ≤ err a z * z ^ k * d := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (exp_pos _).le _)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hh.le)))).trans h₁
  have he₂ := mul_le_mul_of_nonneg_right hf (show 0 ≤ 4 * step a * err a z by positivity)
  have he₃ := mul_le_mul hF (q.rate_tiny hz) hr.le (Nat.cast_nonneg d)
  have he₄ := mul_le_mul_of_nonneg_right (q.tiny hz hz' hk) (Nat.cast_nonneg d)
  have he₅ := mul_le_mul_of_nonneg_right (q.growth hz hk) (Nat.cast_nonneg d)
  have he₆ := mul_nonneg (show 0 ≤ step a * err a z * z ^ k by positivity) (Nat.cast_nonneg d)
  have hsum : F' - s * shrink a z ^ k =
      (F' - M) + (M - F * exp (-step a) ^ k) +
      (F - s * z ^ k) * exp (-step a) ^ k := by
    unfold shrink
    rw [mul_pow]
    ring
  rw [hsum]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₃ h₂)) he₁).trans ?_)
  unfold tol
  linarith only [he₂, he₃, he₄, he₅, he₆]

end Scale

end

end SpectralFactors.Nibble
