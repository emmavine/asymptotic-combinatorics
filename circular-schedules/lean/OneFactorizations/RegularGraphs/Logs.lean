module

public import OneFactorizations.Entropy.Evaluation

@[expose] public section

/-!
# Two Taylor bounds for `log (1 - x)`
-/

namespace OneFactorizations.RegularGraphs

open Finset

noncomputable section

lemma log_one_sub_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; linarith) 1
  rw [abs_of_nonneg hx0] at h
  simp only [sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at h
  rw [add_comm] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hx (sq_nonneg x)
  norm_num
  nlinarith

lemma log_one_sub_three {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |Real.log (1 - x) + x + x ^ 2 / 2| ≤ 2 * x ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; linarith) 2
  rw [abs_of_nonneg hx0] at h
  simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, zero_add, pow_one,
    div_one] at h
  have e : x + x ^ (1 + 1) / (1 + 1) + Real.log (1 - x) = Real.log (1 - x) + x + x ^ 2 / 2 := by
    norm_num; ring
  rw [e] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hx (pow_nonneg hx0 3)
  norm_num
  nlinarith

end

end OneFactorizations.RegularGraphs
