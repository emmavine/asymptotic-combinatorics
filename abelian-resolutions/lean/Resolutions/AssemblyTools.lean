module

public import Resolutions.Statement
public import Resolutions.Basic
public import Groups.Labels.Asym

/-!
# Tools for the main theorem
-/

@[expose] public section

namespace Resolutions

open Finset Filter

/-- A smaller exponent and a larger constant. -/
theorem power_mono {c c' C C' : ℝ} {n : ℕ} (hn : 1 ≤ n) (hc : c' ≤ c) (hC : C ≤ C') (h0 : 0 ≤ C') :
    C * (n : ℝ) ^ (2 - c) ≤ C' * (n : ℝ) ^ (2 - c') := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc C * (n : ℝ) ^ (2 - c) ≤ C' * (n : ℝ) ^ (2 - c) := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)
    _ ≤ C' * (n : ℝ) ^ (2 - c') := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1 (by linarith)) h0

theorem estimate_mono {c c' C C' : ℝ} {N R : ℕ} (hN : 1 ≤ N) (hc : c' ≤ c) (hC : C ≤ C') (h0 : 0 ≤ C') (h : Estimate c C N R) :
    Estimate c' C' N R :=
  le_trans h (power_mono hN hc hC h0)

/-- The estimate contains the existence, for `N` large. -/
theorem pos_of_estimate {c : ℝ} (hc : 0 < c) (C : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, Estimate c C N R → 0 < R := by
  filter_upwards [eventually_ge_atTop 2, Groups.Labels.log_ge 5,
    ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (12 * C)] with N N2 l hC R h
  by_contra q
  have q : R = 0 := by omega
  have N2 : (2 : ℝ) ≤ N := by exact_mod_cast N2
  have np : (0 : ℝ) < N := by linarith
  unfold Estimate at h
  rw [q, Nat.cast_zero, Real.log_zero, zero_sub, abs_neg] at h
  have l2 : Real.log (N / 2) = Real.log N - Real.log 2 := Real.log_div np.ne' (by norm_num)
  have l3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have a : (N : ℝ) ^ 2 / 12 ≤ (N : ℝ) * (N - 1) / 6 := by nlinarith
  have b : (N : ℝ) ^ 2 / 12 ≤ (N : ℝ) * (N - 1) / 6 * (Real.log (N / 2) - 3) := by
    have p : 0 ≤ (N : ℝ) ^ 2 / 12 := by positivity
    exact a.trans (le_mul_of_one_le_right (p.trans a) (by rw [l2]; linarith))
  have x0 : 0 < (N : ℝ) ^ (2 - c) := Real.rpow_pos_of_pos np _
  have h2 : 12 * C * (N : ℝ) ^ (2 - c) < (N : ℝ) ^ c * (N : ℝ) ^ (2 - c) := mul_lt_mul_of_pos_right hC x0
  have h3 : (N : ℝ) ^ c * (N : ℝ) ^ (2 - c) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_add np, ← Real.rpow_natCast]; congr 1; push_cast; ring
  have h4 := le_abs_self ((N : ℝ) * (N - 1) / 6 * (Real.log (N / 2) - 3))
  linarith

theorem large_pow (d : ℕ) : d ≤ 2 ^ (2 * d) - 1 ∧ d ≤ 3 ^ d ∧ d ≤ 2 ^ (2 * d + 1) - 1 := by
  have h1 : 2 * d < 2 ^ (2 * d) := Nat.lt_two_pow_self
  have h2 : 2 * d + 1 < 2 ^ (2 * d + 1) := Nat.lt_two_pow_self
  have h3 : d < 3 ^ d := Nat.lt_pow_self (by norm_num)
  omega

end Resolutions
