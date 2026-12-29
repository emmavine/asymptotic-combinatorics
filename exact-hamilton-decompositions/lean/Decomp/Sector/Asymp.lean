module

public import ArcMarginals.Realization.SlicingEstimates.Tools

@[expose] public section

/-!
# Eventual inequalities between powers and exponentials of `n`
-/

namespace Decomp.Sector

open Filter Topology Realization.Slicing

/-- `c n ^ x ≤ n ^ y` for large `n`, if `x < y`. -/
lemma ev_pow (c : ℝ) {x y : ℝ} (h : x < y) : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ x ≤ (n : ℝ) ^ y := ev_rpow c h

lemma ev_ge (c : ℝ) {x : ℝ} (h : 0 < x) : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ x := by
  filter_upwards [ev_rpow c h] with n hn
  simpa using hn

/-- `c n ^ k exp (- n ^ ρ) ≤ n ^ (-L)` for large `n`. -/
lemma ev_exp_pow (c k L : ℝ) {ρ : ℝ} (h : 0 < ρ) : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ k * Real.exp (-(n : ℝ) ^ ρ) ≤ (n : ℝ) ^ (-L) := by
  filter_upwards [ev_exp c (k + L) h, eventually_ge_atTop 1] with n h1 h2
  have n0 : (0 : ℝ) < n := by exact_mod_cast h2
  rw [Real.rpow_neg n0.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos n0 _)]
  rw [Real.rpow_add n0] at h1
  linarith

/-- `c n ^ k exp (- n ^ ρ) ≤ exp (- n ^ ρ')` for large `n`, if `ρ' < ρ`. -/
lemma ev_exp_exp (c k : ℝ) {ρ ρ' : ℝ} (h0 : 0 < ρ) (h : ρ' < ρ) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ k * Real.exp (-(n : ℝ) ^ ρ) ≤ Real.exp (-(n : ℝ) ^ ρ') := by
  set r := (max ρ' 0 + ρ) / 2 with hr
  have m0 : max ρ' 0 < ρ := max_lt h h0
  have r1 : r < ρ := by linarith
  have r0 : 0 < r := by have := le_max_right ρ' 0; linarith
  have r2 : ρ' < r := by have := le_max_left ρ' 0; linarith
  filter_upwards [ev_exp c k r0, ev_rpow 2 r1, ev_rpow 1 r2] with n h1 h2 h3
  have e : Real.exp (-(n : ℝ) ^ ρ) ≤ Real.exp (-(n : ℝ) ^ r) * Real.exp (-(n : ℝ) ^ ρ') := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  by_cases c0 : 0 ≤ c * (n : ℝ) ^ k
  · refine (mul_le_mul_of_nonneg_left e c0).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h1
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.1 c0).le (Real.exp_pos _).le).trans (Real.exp_pos _).le

lemma ev_two : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2

/-- Products of powers. -/
lemma rpow_mul_rpow {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) : (n : ℝ) ^ x * (n : ℝ) ^ y = (n : ℝ) ^ (x + y) :=
  (Real.rpow_add (by exact_mod_cast hn) x y).symm

lemma rpow_mono {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (h : x ≤ y) : (n : ℝ) ^ x ≤ (n : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h

lemma rpow_pos {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : 0 < (n : ℝ) ^ x := Real.rpow_pos_of_pos (by exact_mod_cast hn) x

lemma rpow_pow (n : ℕ) (x : ℝ) (j : ℕ) : ((n : ℝ) ^ x) ^ j = (n : ℝ) ^ (x * j) := by
  rw [Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast]

end Decomp.Sector
