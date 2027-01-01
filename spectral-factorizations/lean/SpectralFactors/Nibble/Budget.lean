module

public import SpectralFactors.Nibble.Scale

@[expose] public section

/-! Total error permitted per round and the stopping rule. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

variable {d D : ℕ} {a z : ℝ}

namespace Scale

variable (q : Scale d D a)

include q

lemma cost_small (hz : a ≤ z) : 400 * a ^ 116 ≤ a * step a * z := by
  have ha := q.pos
  have hx : 400 * a ^ 54 ≤ 1 := by linarith [q.pow_small (i := 54) (by decide)]
  calc
    _ = (400 * a ^ 54) * a ^ 62 := by ring
    _ ≤ 1 * a ^ 62 := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = a * step a * a := by unfold step; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (mul_nonneg ha.le q.step_pos.le)

lemma shrink_gap (hz : a ≤ z) :
    (1 - step a) * step a * z ≤ z - shrink a z := by
  have hh := q.step_pos
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |-step a| ≤ 1 by rw [abs_neg,abs_of_pos hh]; exact q.step_le.trans q.one))).2
  unfold shrink
  linarith [mul_le_mul_of_nonneg_right he (q.pos.le.trans hz)]

lemma cost_constant :
    (2 + a) * (1 + a) + a ≤ (2 + 20 * a) * (1 - step a) := by
  have ha := q.pos
  nlinarith [q.small, mul_le_mul_of_nonneg_left q.step_le
    (show 0 ≤ 2 + 20 * a by positivity)]

lemma cost (hz : a ≤ z) {m U : ℝ} (hm : 0 ≤ m)
    (hu : U ≤ (1 + 2 * err a z) * z * m) :
    (2 + 2 * err a z) * step a * U + 400 * a ^ 116 * m ≤
      (2 + 20 * a) * m * (z - shrink a z) := by
  have hp := q.pos.trans_le hz
  have hh := q.step_pos
  have he := q.err_pos hz
  have ha := q.pos
  have h₁ := q.err_small hz
  calc
    _ ≤ (2 + 2 * err a z) * step a * ((1 + 2 * err a z) * z * m)
        + a * step a * z * m := add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
      (mul_le_mul_of_nonneg_right (q.cost_small hz) hm)
    _ ≤ (2 + a) * step a * ((1 + a) * z * m) + a * step a * z * m := by gcongr
    _ = ((2 + a) * (1 + a) + a) * (step a * z * m) := by ring
    _ ≤ ((2 + 20 * a) * (1 - step a)) * (step a * z * m) :=
      mul_le_mul_of_nonneg_right q.cost_constant (by positivity)
    _ = (2 + 20 * a) * m * ((1 - step a) * step a * z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (q.shrink_gap hz) (by positivity)

lemma terminal_scale (hz : a ≤ z) (ht : z ≤ 2 * a) :
    (1 + 2 * err a z) * z ≤ 3 * a := by
  have he := q.err_small hz
  have ha := q.pos
  have hp := ha.trans_le hz
  calc
    _ ≤ (1 + a) * (2 * a) := by gcongr
    _ ≤ _ := by nlinarith [q.small]

/-- Number of steps can be specified by any upper bound reaching the target. -/
lemma rounds : ∃ n : ℕ, exp (-step a) ^ n ≤ 2 * a := by
  have hh := q.step_pos
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-step a)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hh))
  exact (ht.eventually (gt_mem_nhds (show (0:ℝ) < 2 * a by linarith [q.pos]))).exists.imp
    (fun n hn => le_of_lt hn)

end Scale

end

end SpectralFactors.Nibble
