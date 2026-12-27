module

public import HamBip.Balance.Signed

/-!
# `SignBalance` (Proposition 5.3 of the article, upper bound)

`((k+n-1)! / (k-1)!)^k` against `gaussMain n k`: the quotient is at most `2^(-n) (3 (n+1)^k)^k k`, because `2 k^k ≤ (k!)²` for `k ≥ 4`.
-/

@[expose] public section

namespace HamBip.Balance

open Finset Equiv Filter
open LatinSeq (gaussW gaussMain bsize)
open scoped Classical Topology

theorem asc_step (k n : ℕ) : k * (k + 1).ascFactorial n = (k + n) * k.ascFactorial n := by
  rw [Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_prod_range]
  have a := prod_range_succ (fun i => k + i) n
  have b : ∏ i ∈ range (n + 1), (k + i) = (∏ i ∈ range n, (k + 1 + i)) * k := by
    rw [prod_range_succ']
    congr 1
    exact prod_congr rfl fun i _ => by ring
  rw [mul_comm k, ← b, a, mul_comm]

theorem asc_le (n k : ℕ) : (k + 1).ascFactorial n ≤ n.factorial * (n + 1) ^ k := by
  induction k with
  | zero => rw [zero_add, Nat.one_ascFactorial, pow_zero, mul_one]
  | succ k ih =>
    have s := asc_step (k + 1) n
    refine Nat.le_of_mul_le_mul_left (c := k + 1) ?_ (Nat.succ_pos k)
    rw [s, pow_succ]
    calc (k + 1 + n) * (k + 1).ascFactorial n ≤ ((k + 1) * (n + 1)) * (n.factorial * (n + 1) ^ k) := Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by ring

/-- An upper bound of Stirling's type. -/
theorem fac_le (n : ℕ) (hn : 1 ≤ n) : (n.factorial : ℝ) ≤ Real.exp 1 * n * ((n : ℝ) / Real.exp 1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e0 := Real.exp_pos 1
    have key : Real.exp 1 * (n : ℝ) ^ (n + 1) ≤ ((n : ℝ) + 1) ^ (n + 1) := by
      have l := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
      have l2 : 1 ≤ ((n + 1 : ℕ) : ℝ) * Real.log (((n : ℝ) + 1) / n) := by
        have e : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by field_simp; ring
        rw [e, div_le_iff₀ (by positivity)] at l
        push_cast; linarith
      have l3 := Real.exp_le_exp.2 l2
      rw [Real.exp_nat_mul, Real.exp_log (by positivity), div_pow, le_div_iff₀ (by positivity)] at l3
      exact l3
    rw [Nat.factorial_succ]
    push_cast
    calc ((n : ℝ) + 1) * n.factorial ≤ (n + 1) * (Real.exp 1 * n * ((n : ℝ) / Real.exp 1) ^ n) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (n + 1) * (Real.exp 1 * (n : ℝ) ^ (n + 1)) / Real.exp 1 ^ n := by rw [div_pow]; field_simp; ring
      _ ≤ (n + 1) * ((n : ℝ) + 1) ^ (n + 1) / Real.exp 1 ^ n :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left key (by positivity)) (by positivity)
      _ = _ := by rw [div_pow]; field_simp; ring

theorem two_pow_le (k : ℕ) (hk : 4 ≤ k) : 2 * (k : ℝ) ^ k ≤ (k.factorial : ℝ) ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have kR : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have k0 : (0 : ℝ) < k := by linarith
    have s : ((k : ℝ) + 1) ^ k ≤ ((k : ℝ) + 1) * (k : ℝ) ^ k := by
      have a := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (k : ℝ))) k
      rw [← Real.exp_nat_mul, mul_one_div_cancel k0.ne'] at a
      have b : (k : ℝ) + 1 = (1 / k + 1) * k := by field_simp; ring
      calc ((k : ℝ) + 1) ^ k = (1 / (k : ℝ) + 1) ^ k * (k : ℝ) ^ k := by rw [← mul_pow, ← b]
        _ ≤ (k + 1) * (k : ℝ) ^ k := mul_le_mul_of_nonneg_right (a.trans (by linarith [Real.exp_one_lt_d9])) (by positivity)
    rw [Nat.factorial_succ]
    push_cast
    calc 2 * ((k : ℝ) + 1) ^ (k + 1) = 2 * (k + 1) * ((k : ℝ) + 1) ^ k := by ring
      _ ≤ 2 * (k + 1) * ((k + 1) * (k : ℝ) ^ k) := mul_le_mul_of_nonneg_left s (by positivity)
      _ = (k + 1) ^ 2 * (2 * (k : ℝ) ^ k) := by ring
      _ ≤ (k + 1) ^ 2 * (k.factorial : ℝ) ^ 2 := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

/-- The lower bound of the main term. -/
theorem main_ge {n k : ℕ} (hn : 1 ≤ n) (hk : 4 ≤ k) : 2 ^ n * ((n : ℝ) / Real.exp 1) ^ (n * k) / k ≤ gaussMain n k := by
  have kR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e0 := Real.exp_pos 1
  unfold gaussMain
  have a1 : 2 ^ n * ((n : ℝ) / Real.exp 1) ^ (n * k) ≤ (k.factorial : ℝ) ^ (2 * n) * ((n : ℝ) / (Real.exp 1 * k)) ^ (n * k) := by
    have h := pow_le_pow_left₀ (by positivity) (two_pow_le k hk) n
    have e : ((n : ℝ) / Real.exp 1) ^ (n * k) = ((n : ℝ) / (Real.exp 1 * k)) ^ (n * k) * ((k : ℝ) ^ k) ^ n := by
      rw [← pow_mul, mul_comm k n, ← mul_pow]; congr 1; field_simp
    rw [e, pow_mul (k.factorial : ℝ) 2 n]
    calc _ = (2 * (k : ℝ) ^ k) ^ n * ((n : ℝ) / (Real.exp 1 * k)) ^ (n * k) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have a2 : 1 ≤ (2 * Real.pi * n) ^ ((k : ℝ) - 1 / 2) := Real.one_le_rpow (by nlinarith [Real.pi_gt_three]) (by linarith)
  have a3 : 1 / (k : ℝ) ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have a4 : 1 ≤ (1 - 1 / ((k : ℝ) - 1) ^ 2) ^ (-(((k : ℝ) - 1) ^ 2 / 2)) := by
    have : 1 / ((k : ℝ) - 1) ^ 2 < 1 := by rw [div_lt_one (by nlinarith)]; nlinarith
    have k1 : 0 < (k : ℝ) - 1 := by linarith
    have h0 : 0 < 1 / ((k : ℝ) - 1) ^ 2 := by positivity
    have h1 : 0 < ((k : ℝ) - 1) ^ 2 / 2 := by positivity
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
  have b1 : 0 ≤ 2 ^ n * ((n : ℝ) / Real.exp 1) ^ (n * k) := by positivity
  have c1 := a1.trans (le_mul_of_one_le_right (b1.trans a1) a2)
  have c2 := mul_le_mul c1 a3 (by positivity) (b1.trans c1)
  have c0 : 0 ≤ 2 ^ n * ((n : ℝ) / Real.exp 1) ^ (n * k) * (1 / (k : ℝ)) := by positivity
  have c3 := c2.trans (le_mul_of_one_le_right (c0.trans c2) a4)
  rw [mul_one_div] at c3
  exact c3

theorem eventually_num : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 4 * (n : ℝ) ^ (1 / 100 : ℝ) * (1 + 2 * Real.log (n + 1)) + (n : ℝ) ^ (1 / 10 : ℝ) ≤ n / 2 := by
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have l1 := (isLittleO_log_rpow_atTop (r := 1 / 10) (by norm_num)).def (show (0 : ℝ) < 1 by norm_num)
  have l2 := (tendsto_rpow_atTop (y := 89 / 100) (by norm_num)).eventually_ge_atTop 42
  filter_upwards [cast.eventually l1, cast.eventually l2, eventually_ge_atTop 2] with n h1 h2 h3
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast h3
  have n1 : (1 : ℝ) ≤ n := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  refine ⟨by omega, ?_⟩
  rw [Real.norm_of_nonneg (Real.log_nonneg n1), Real.norm_of_nonneg (Real.rpow_nonneg n0.le _), one_mul] at h1
  have l : Real.log (n + 1) ≤ 2 * (n : ℝ) ^ (1 / 10 : ℝ) := by
    have : Real.log (n + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_pow] at this
    push_cast at this; linarith
  have a1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow n1 (by norm_num)
  have a2 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) := Real.one_le_rpow n1 (by norm_num)
  have m : (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (89 / 100 : ℝ) = n := by
    rw [← Real.rpow_add n0, ← Real.rpow_add n0]; norm_num
  generalize (n : ℝ) ^ (1 / 10 : ℝ) = x at *
  generalize (n : ℝ) ^ (1 / 100 : ℝ) = y at *
  generalize (n : ℝ) ^ (89 / 100 : ℝ) = z at *
  have xy : 0 ≤ y * x := by positivity
  have b1 : 4 * y * (1 + 2 * Real.log (n + 1)) ≤ 4 * y * (5 * x) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have b2 : x ≤ y * x := le_mul_of_one_le_left (by linarith) a2
  have b3 : y * x * 42 ≤ n := by rw [← m]; exact mul_le_mul_of_nonneg_left h2 xy
  linarith

/-- **Proposition 5.3**, upper bound. -/
theorem signBalance : SignBalance := by
  filter_upwards [eventually_num] with n ⟨hn, num⟩ m hm hb
  refine (signed_sum n (2 * m)).trans ?_
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * m := ⟨_, rfl⟩
  have k4 : 4 ≤ k := by omega
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have kR : (4 : ℝ) ≤ k := by exact_mod_cast k4
  have k0 : (0 : ℝ) < k := by linarith
  have e0 := Real.exp_pos 1
  have kb : (k : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (1 / 100 : ℝ) := by
    have h1 : (m : ℝ) ≤ (n : ℝ) ^ (1 / 200 : ℝ) :=
      le_trans (by exact_mod_cast hb) (Nat.floor_le (Real.rpow_nonneg n0.le _) : (bsize n : ℝ) ≤ (n : ℝ) ^ (1 / 200 : ℝ))
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg m) h1 2
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 200 : ℝ)) 2, ← Real.rpow_mul n0.le] at h2
    norm_num at h2
    rw [hk]; push_cast
    calc (2 * (m : ℝ)) ^ 2 = 4 * (m : ℝ) ^ 2 := by ring
      _ ≤ _ := by norm_num; linarith
  rw [← hk]
  -- the upper bound of the signed sum
  have up : ((k.ascFactorial n : ℕ) : ℝ) ^ k ≤ ((n : ℝ) / Real.exp 1) ^ (n * k) * (3 * ((n : ℝ) + 1) ^ k) ^ k := by
    have h1 : ((k.ascFactorial n : ℕ) : ℝ) ≤ ((n : ℝ) / Real.exp 1) ^ n * (3 * ((n : ℝ) + 1) ^ k) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have a : (((j + 1).ascFactorial n : ℕ) : ℝ) ≤ n.factorial * ((n : ℝ) + 1) ^ j := by exact_mod_cast asc_le n j
      refine a.trans ?_
      calc (n.factorial : ℝ) * ((n : ℝ) + 1) ^ j ≤ Real.exp 1 * n * ((n : ℝ) / Real.exp 1) ^ n * ((n : ℝ) + 1) ^ j :=
            mul_le_mul_of_nonneg_right (fac_le n hn) (by positivity)
        _ ≤ 3 * (n + 1) * ((n : ℝ) / Real.exp 1) ^ n * ((n : ℝ) + 1) ^ j := by
            have : Real.exp 1 * n ≤ 3 * (n + 1) := by nlinarith [Real.exp_one_lt_d9]
            gcongr
        _ = _ := by rw [pow_succ]; ring
    calc _ ≤ (((n : ℝ) / Real.exp 1) ^ n * (3 * ((n : ℝ) + 1) ^ k)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 k
      _ = _ := by rw [mul_pow, ← pow_mul]
  refine up.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (main_ge hn k4) (Real.exp_pos _).le))
  -- the exponents
  have small : (3 * ((n : ℝ) + 1) ^ k) ^ k ≤ Real.exp (-((n : ℝ) ^ (1 / 10 : ℝ))) * (2 ^ n / k) := by
    have l0 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
    have b1 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
    have b1' : 3 * ((n : ℝ) + 1) ^ k ≤ Real.exp (2 + k * Real.log (n + 1)) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]
      exact mul_le_mul_of_nonneg_right b1 (by positivity)
    have b2 : (3 * ((n : ℝ) + 1) ^ k) ^ k ≤ Real.exp (k * (2 + k * Real.log (n + 1))) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) b1' k
    have b3 : (k : ℝ) ≤ Real.exp k := by have := Real.add_one_le_exp (k : ℝ); linarith
    have b4 : Real.exp (n / 2) ≤ 2 ^ n := by
      have : Real.exp (1 / 2) ≤ 2 := by
        rw [← Real.le_log_iff_exp_le two_pos]; linarith [Real.log_two_gt_d9]
      calc Real.exp (n / 2) = Real.exp (1 / 2) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le this n
    refine b2.trans ?_
    rw [mul_div_assoc', le_div_iff₀ k0]
    calc Real.exp (k * (2 + k * Real.log (n + 1))) * k ≤ Real.exp (k * (2 + k * Real.log (n + 1))) * Real.exp k :=
          mul_le_mul_of_nonneg_left b3 (Real.exp_pos _).le
      _ ≤ Real.exp (-((n : ℝ) ^ (1 / 10 : ℝ))) * Real.exp (n / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have c1 : 3 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          have c2 : (k : ℝ) ^ 2 * Real.log (n + 1) ≤ 4 * (n : ℝ) ^ (1 / 100 : ℝ) * Real.log (n + 1) := mul_le_mul_of_nonneg_right kb l0
          have c3 : 0 ≤ 4 * (n : ℝ) ^ (1 / 100 : ℝ) * Real.log (n + 1) := by positivity
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left b4 (Real.exp_pos _).le
  calc _ ≤ ((n : ℝ) / Real.exp 1) ^ (n * k) * (Real.exp (-((n : ℝ) ^ (1 / 10 : ℝ))) * (2 ^ n / k)) := mul_le_mul_of_nonneg_left small (by positivity)
    _ = _ := by ring

end HamBip.Balance
