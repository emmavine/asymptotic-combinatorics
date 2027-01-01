module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit numerical estimate for symmetric powers -/

@[expose] public section

namespace ProperPlex.Phases

/-- An elementary factorial bound from one term of the exponential series. -/
theorem factorial_lower (r : ℕ) : ((r : ℝ) / 3) ^ r ≤ (r.factorial : ℝ) := by
  have hp : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have he := Real.pow_div_factorial_le_exp r (Nat.cast_nonneg r) r
  have hexp : Real.exp r = Real.exp 1 ^ r := by rw [← Real.exp_nat_mul, mul_one]
  rw [div_le_iff₀ hp, hexp] at he
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm (r.factorial : ℝ)]
  exact he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le r) hp.le)

theorem power_threshold {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {T : ℝ} (hT : 0 ≤ T) (ht : 12 * T ≤ (n : ℝ) * r) :
    2 * ((n + r - 1).choose r : ℝ) * T ^ r ≤ ((n : ℝ) ^ r) ^ 2 := by
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have ha : ((n + r - 1).choose r : ℝ) * (r.factorial : ℝ) ≤ (2 * (n : ℝ)) ^ r := by
    have hc := (Nat.choose_le_pow_div (α := ℝ) r (n + r - 1))
    rw [le_div_iff₀ hf] at hc
    exact hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast (show n + r - 1 ≤ 2 * n by omega)) r)
  have htwo : (2 : ℝ) ≤ 2 ^ r := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
  have hb : 4 * (n : ℝ) * T ≤ (n : ℝ) ^ 2 * (r / 3 : ℝ) := by
    have := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
    linarith
  apply le_of_mul_le_mul_right _ hf
  calc
    _ = 2 * (((n + r - 1).choose r : ℝ) * r.factorial) * T ^ r := by ring
    _ ≤ 2 ^ r * (2 * (n : ℝ)) ^ r * T ^ r :=
      mul_le_mul_of_nonneg_right (mul_le_mul htwo ha (by positivity) (by positivity))
        (pow_nonneg hT _)
    _ = (4 * (n : ℝ) * T) ^ r := by rw [← mul_pow, ← mul_pow]; congr 1; ring
    _ ≤ ((n : ℝ) ^ 2 * (r / 3 : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) hb r
    _ = ((n : ℝ) ^ r) ^ 2 * (r / 3 : ℝ) ^ r := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_lower r) (sq_nonneg _)

end ProperPlex.Phases
