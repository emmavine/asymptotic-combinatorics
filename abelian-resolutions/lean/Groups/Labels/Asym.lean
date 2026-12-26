module

public import Groups.Steps

/-!
# Lists of balanced operations: the inequalities for large `n`
-/

@[expose] public section

namespace Groups.Labels

open Filter

/-- Powers of the logarithm are smaller than any power of `n`. -/
theorem log_pow_le (A : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, A * Real.log n ^ k ≤ (n : ℝ) ^ δ := by
  set ε := δ / (2 * k + 2) with hε
  have k0 : (0 : ℝ) < 2 * k + 2 := by positivity
  have ε0 : 0 < ε := div_pos hδ k0
  have t := (tendsto_rpow_atTop (show 0 < δ / 2 by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_ge_atTop (|A| * (1 / ε) ^ k), eventually_ge_atTop 1] with n hn n1
  simp only [Function.comp_apply] at hn
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have n0 : (0 : ℝ) ≤ n := by linarith
  have l0 : 0 ≤ Real.log n := Real.log_nonneg n1'
  have h := Real.log_le_rpow_div n0 ε0
  have h1 : Real.log n ^ k ≤ (1 / ε) ^ k * (n : ℝ) ^ (δ / 2) := by
    refine (pow_le_pow_left₀ l0 h k).trans ?_
    rw [div_eq_mul_one_div, mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0]
    refine Real.rpow_le_rpow_of_exponent_le n1' ?_
    rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ k0 two_pos]
    nlinarith
  calc A * Real.log n ^ k ≤ |A| * Real.log n ^ k := mul_le_mul_of_nonneg_right (le_abs_self A) (pow_nonneg l0 k)
    _ ≤ |A| * ((1 / ε) ^ k * (n : ℝ) ^ (δ / 2)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
    _ = |A| * (1 / ε) ^ k * (n : ℝ) ^ (δ / 2) := by ring
    _ ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg n0 _)
    _ = (n : ℝ) ^ δ := by rw [← Real.rpow_add (by linarith)]; congr 1; ring

/-- `A (log n)^k n^x ≤ n^y` for `x < y`. -/
theorem log_pow_mul_le (A : ℝ) (k : ℕ) {x y : ℝ} (h : x < y) :
    ∀ᶠ n : ℕ in atTop, A * Real.log n ^ k * (n : ℝ) ^ x ≤ (n : ℝ) ^ y := by
  filter_upwards [log_pow_le A k (sub_pos.2 h), eventually_ge_atTop 1] with n hn n1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  refine (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg n0.le x)).trans (le_of_eq ?_)
  rw [← Real.rpow_add n0]; congr 1; ring

theorem log_ge (A : ℝ) : ∀ᶠ n : ℕ in atTop, A ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop A

end Groups.Labels
