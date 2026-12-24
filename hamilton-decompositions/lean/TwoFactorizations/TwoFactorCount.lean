module

public import TwoFactorizations.TwoFactorCountRec

/-!
# The number of 2-factors: the asymptotic expansion

`tc n / n!` is the coefficient of `x^n` in `exp (-x/2 - x²/4) (1-x)^(-1/2)`: both sequences satisfy the same recurrence.
Hence `tc n / n! = ∑ c_k d_{n-k}`, with `d_m = C(2m,m) / 4^m` and `c_k` the (fast decreasing) coefficients of the
exponential. Then `d_{n-k} / d_n = 1 + k/(2n) + O(4^k / n²)` and `d_n √(πn) = exp (-1/(8n) + O(n⁻²))` (Wallis).
-/

@[expose] public section

namespace TwoFactorizations.TFC

open Finset Filter
open scoped Topology

noncomputable section

/-! ## The coefficients -/

/-- Coefficients of `exp (-x/2)`. -/
def e1 (i : ℕ) : ℝ := (-(1 / 2)) ^ i / i.factorial

/-- Coefficients of `exp (-x²/4)`. -/
def e2 (k : ℕ) : ℝ := if Even k then (-(1 / 4)) ^ (k / 2) / (k / 2).factorial else 0

/-- Coefficients of `(1-x)^(-1/2)`. -/
def dd (m : ℕ) : ℝ := (Nat.centralBinom m : ℝ) / 4 ^ m

/-- Coefficients of `exp (-x/2 - x²/4)`. -/
def cc (k : ℕ) : ℝ := ∑ p ∈ antidiagonal k, e1 p.1 * e2 p.2

/-- Coefficients of the product. -/
def bb (n : ℕ) : ℝ := ∑ p ∈ antidiagonal n, cc p.1 * dd p.2

lemma e1_succ (i : ℕ) : e1 (i + 1) * (i + 1) = -(1 / 2) * e1 i := by
  unfold e1
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma e2_one : e2 1 = 0 := by unfold e2; simp

lemma e2_succ (k : ℕ) : e2 (k + 2) * (k + 2) = -(1 / 2) * e2 k := by
  unfold e2
  have h : Even (k + 2) ↔ Even k := by rw [Nat.even_add]; simp
  by_cases hk : Even k
  · rw [if_pos (h.2 hk), if_pos hk]
    obtain ⟨r, rfl⟩ := hk
    rw [show (r + r + 2) / 2 = r + 1 by omega, show (r + r) / 2 = r by omega, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring
  · rw [if_neg (fun hc => hk (h.1 hc)), if_neg hk]; ring

lemma dd_pos (m : ℕ) : 0 < dd m := by
  unfold dd
  have : (0 : ℝ) < Nat.centralBinom m := by exact_mod_cast Nat.centralBinom_pos m
  positivity

lemma dd_succ (m : ℕ) : dd (m + 1) * (m + 1) = (m + 1 / 2) * dd m := by
  unfold dd
  have h : ((m : ℝ) + 1) * Nat.centralBinom (m + 1) = 2 * (2 * m + 1) * Nat.centralBinom m := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  rw [pow_succ]
  field_simp
  linear_combination 2 * h

open PowerSeries in
lemma ode1 : derivative (PowerSeries.mk e1) = C (-(1 / 2)) * PowerSeries.mk e1 := by
  ext n
  rw [coeff_derivative, coeff_mk, coeff_C_mul, coeff_mk]
  exact e1_succ n

open PowerSeries in
lemma ode2 : derivative (PowerSeries.mk e2) = C (-(1 / 2)) * (X * PowerSeries.mk e2) := by
  ext n
  rw [coeff_derivative, coeff_mk, coeff_C_mul]
  rcases n with _ | n
  · rw [coeff_zero_X_mul, zero_add, e2_one]; simp
  · rw [coeff_succ_X_mul, coeff_mk]
    have := e2_succ n
    push_cast
    linear_combination this

open PowerSeries in
lemma odeD : (1 - X) * derivative (PowerSeries.mk dd) = C (1 / 2) * PowerSeries.mk dd := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_derivative, coeff_mk, coeff_C_mul, coeff_mk]
  rcases n with _ | n
  · rw [coeff_zero_X_mul]
    have := dd_succ 0
    push_cast at this ⊢
    linear_combination this
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_mk]
    have := dd_succ (n + 1)
    push_cast at this ⊢
    linear_combination this

open PowerSeries in
lemma cc_eq : PowerSeries.mk cc = PowerSeries.mk e1 * PowerSeries.mk e2 := by
  ext n; rw [coeff_mk, coeff_mul]; simp only [coeff_mk]; rfl

open PowerSeries in
lemma bb_eq : PowerSeries.mk bb = PowerSeries.mk cc * PowerSeries.mk dd := by
  ext n; rw [coeff_mk, coeff_mul]; simp only [coeff_mk]; rfl

open PowerSeries in
lemma odeC : derivative (PowerSeries.mk cc) = C (-(1 / 2)) * PowerSeries.mk cc + C (-(1 / 2)) * (X * PowerSeries.mk cc) := by
  rw [cc_eq, Derivation.leibniz, ode1, ode2, smul_eq_mul, smul_eq_mul]
  ring

open PowerSeries in
lemma odeB : (1 - X) * derivative (PowerSeries.mk bb) = C (1 / 2) * (X ^ 2 * PowerSeries.mk bb) := by
  rw [bb_eq, Derivation.leibniz, odeC, smul_eq_mul, smul_eq_mul]
  have h := odeD
  have hc : (C (-(1 / 2)) : PowerSeries ℝ) = -C (1 / 2) := by rw [← map_neg]
  rw [hc]
  linear_combination (PowerSeries.mk cc) * h

lemma cc_zero : cc 0 = 1 := by simp [cc, e1, e2]

lemma bb_zero : bb 0 = 1 := by simp [bb, cc_zero, dd]

open PowerSeries in
lemma cc_one : cc 1 = -(1 / 2) := by
  have h := congrArg (coeff 0) odeC
  rw [coeff_derivative, map_add, coeff_C_mul, coeff_C_mul, coeff_zero_X_mul, coeff_mk, coeff_mk, cc_zero] at h
  push_cast at h
  linear_combination h

open PowerSeries in
lemma cc_rec (k : ℕ) : cc (k + 2) * (k + 2) = -(1 / 2) * (cc (k + 1) + cc k) := by
  have h := congrArg (coeff (k + 1)) odeC
  rw [coeff_derivative, map_add, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_mk] at h
  push_cast at h
  linear_combination h

open PowerSeries in
lemma bb_one : bb 1 = 0 := by
  have h := congrArg (coeff 0) odeB
  rw [sub_mul, one_mul, map_sub, coeff_derivative, coeff_zero_X_mul, coeff_C_mul, coeff_X_pow_mul', coeff_mk] at h
  simpa using h

open PowerSeries in
lemma bb_two : bb 2 = 0 := by
  have h := congrArg (coeff (0 + 1)) odeB
  rw [sub_mul, one_mul, map_sub, coeff_derivative, coeff_succ_X_mul, coeff_derivative,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_mk] at h
  simp only [zero_add, bb_one] at h
  simpa using h

open PowerSeries in
lemma bb_rec (n : ℕ) : bb (n + 3) * (n + 3) = (n + 2) * bb (n + 2) + 1 / 2 * bb n := by
  have h := congrArg (coeff (n + 2)) odeB
  rw [sub_mul, one_mul, map_sub, coeff_derivative, show n + 2 = (n + 1) + 1 from rfl, coeff_succ_X_mul, coeff_derivative,
    coeff_C_mul, show n + 1 + 1 = n + 2 from rfl, coeff_X_pow_mul, coeff_mk, coeff_mk, coeff_mk] at h
  push_cast at h
  linear_combination h

/-- **The generating function**, as an identity between the coefficients. -/
theorem tc_eq (n : ℕ) : (tc n : ℝ) = n.factorial * bb n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [tc, bb_zero]
    | 1 => simp [tc, bb_one]
    | 2 => simp [tc, bb_two]
    | n + 3 =>
      rw [tc_rec, ih (n + 2) (by omega), ih n (by omega)]
      have h := bb_rec n
      have f1 : ((n + 3).factorial : ℝ) = (n + 3) * (n + 2).factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have f2 : ((n + 2).factorial : ℝ) = (n + 2) * ((n + 1) * n.factorial) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      rw [f1]
      linear_combination -((n + 2).factorial : ℝ) * h - (1 / 2) * bb n * f2

/-! ## The size of the coefficients `c_k` -/

lemma cc_abs_le_one : ∀ k, |cc k| ≤ 1 ∧ |cc (k + 1)| ≤ 1 := by
  intro k
  induction k with
  | zero => rw [cc_zero, cc_one]; norm_num
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h := cc_rec k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : |cc (k + 2)| * (k + 2) = 1 / 2 * |cc (k + 1) + cc k| := by
      rw [← abs_of_pos (show (0 : ℝ) < (k : ℝ) + 2 by linarith), ← abs_mul, h, abs_mul]
      norm_num
    have t := abs_add_le (cc (k + 1)) (cc k)
    change |cc (k + 2)| ≤ 1
    have h0 := abs_nonneg (cc (k + 2))
    nlinarith [ih.1, ih.2, mul_nonneg h0 hk]

set_option linter.constructorNameAsVariable false in
-- the linter fails on this proof
/-- `|c_k| ≤ K 16^(-k)`. -/
lemma exists_cc_bound : ∃ K : ℝ, 0 < K ∧ ∀ k, |cc k| ≤ K / 16 ^ k := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 ^ 137 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have small : ∀ k ≤ 137, |cc k| ≤ K / 16 ^ k := by
    intro k hk
    refine (cc_abs_le_one k).1.trans ?_
    rw [le_div_iff₀ (by positivity), one_mul, hK]
    exact pow_le_pow_right₀ (by norm_num) hk
  have big : ∀ k, |cc (k + 136)| ≤ K / 16 ^ (k + 136) ∧ |cc (k + 137)| ≤ K / 16 ^ (k + 137) := by
    intro k
    induction k with
    | zero => exact ⟨small _ (by norm_num), small _ (by norm_num)⟩
    | succ k ih =>
      obtain ⟨i1, i2⟩ := ih
      refine ⟨by rw [show k + 1 + 136 = k + 137 by ring]; exact i2, ?_⟩
      rw [show k + 1 + 137 = k + 136 + 2 by ring]
      have h := cc_rec (k + 136)
      rw [show k + 136 + 1 = k + 137 by ring] at h
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      set z := |cc (k + 136 + 2)| with hz
      have hz0 : 0 ≤ z := abs_nonneg _
      have e : z * (((k + 136 : ℕ) : ℝ) + 2) = 1 / 2 * |cc (k + 137) + cc (k + 136)| := by
        rw [hz, ← abs_of_pos (show (0 : ℝ) < ((k + 136 : ℕ) : ℝ) + 2 by positivity), ← abs_mul, h, abs_mul]
        norm_num
      have t := abs_add_le (cc (k + 137)) (cc (k + 136))
      set w := K / 16 ^ (k + 136 + 2) with hw
      have p1 : (16 : ℝ) ^ (k + 137) = 16 ^ (k + 136) * 16 := by rw [show k + 137 = k + 136 + 1 by ring, pow_succ]
      have p2 : (16 : ℝ) ^ (k + 136 + 2) = 16 ^ (k + 136) * 256 := by rw [pow_add _ (k + 136) 2]; norm_num
      have p0 : (0 : ℝ) < 16 ^ (k + 136) := by positivity
      have w1 : K / 16 ^ (k + 136) = 256 * w := by
        rw [hw, p2]; generalize (16 : ℝ) ^ (k + 136) = q at p0; field_simp
      have w2 : K / 16 ^ (k + 137) = 16 * w := by
        rw [hw, p1, p2]; generalize (16 : ℝ) ^ (k + 136) = q at p0; field_simp; norm_num
      rw [w1] at i1
      rw [w2] at i2
      push_cast at e
      have : 0 ≤ z * k := mul_nonneg hz0 hk
      linarith
  refine ⟨K, hK0, fun k => ?_⟩
  rcases le_total k 137 with h | h
  · exact small k h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact (big j).2

/-! ## The sums of the coefficients -/

lemma summable_geo (K : ℝ) : Summable fun k : ℕ => K / 2 ^ k := by
  have := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left K
  refine this.congr fun k => ?_
  rw [one_div, inv_pow, div_eq_mul_inv]

lemma summable_cc : Summable cc := by
  obtain ⟨K, hK0, hK⟩ := exists_cc_bound
  refine Summable.of_norm_bounded (summable_geo K) fun k => ?_
  rw [Real.norm_eq_abs]
  refine (hK k).trans (div_le_div_of_nonneg_left hK0.le (by positivity) ?_)
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

lemma hasSum_e1 : HasSum e1 (Real.exp (-(1 / 2))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-(1 / 2) : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h

lemma hasSum_e2 : HasSum e2 (Real.exp (-(1 / 4))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-(1 / 4) : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h
  have hinj : Function.Injective fun j : ℕ => 2 * j := fun a b h => by dsimp only at h; omega
  refine (hinj.hasSum_iff (f := e2) (a := Real.exp (-(1 / 4))) ?_).1 ?_
  · intro k hk
    unfold e2
    rw [if_neg]
    rintro ⟨r, rfl⟩
    exact hk ⟨r, by dsimp only; ring⟩
  · convert h using 1
    funext j
    simp [e2]

/-- `∑ c_k = e^(-3/4)`. -/
lemma tsum_cc : ∑' k, cc k = Real.exp (-(3 / 4)) := by
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hasSum_e1.summable.norm hasSum_e2.summable.norm
  rw [hasSum_e1.tsum_eq, hasSum_e2.tsum_eq, ← Real.exp_add] at h
  change _ = ∑' n, cc n at h
  rw [← h]; norm_num

/-- `∑ k c_k = -e^(-3/4)`. -/
lemma summable_kcc : Summable fun k : ℕ => (k : ℝ) * cc k := by
  obtain ⟨K, hK0, hK⟩ := exists_cc_bound
  refine Summable.of_norm_bounded (summable_geo K) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have h1 := mul_le_mul_of_nonneg_left (hK k) (Nat.cast_nonneg (α := ℝ) k)
  refine h1.trans ?_
  have h2 : (k : ℝ) ≤ 8 ^ k := by
    have : k < 8 ^ k := Nat.lt_pow_self (by norm_num)
    exact_mod_cast this.le
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (16 : ℝ) ^ k = 8 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [e]
  have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ K * 2 ^ k by positivity)
  linarith

lemma tsum_kcc : ∑' k : ℕ, (k : ℝ) * cc k = -Real.exp (-(3 / 4)) := by
  have s0 := summable_cc
  have s1 := (summable_nat_add_iff 1).2 s0
  have h1 : ∑' k : ℕ, (k : ℝ) * cc k = -(1 / 2) + ∑' k : ℕ, ((k : ℝ) + 2) * cc (k + 2) := by
    have := summable_kcc.sum_add_tsum_nat_add 2
    rw [← this, sum_range_succ, sum_range_one, cc_one]
    push_cast
    ring
  have h2 : ∑' k : ℕ, ((k : ℝ) + 2) * cc (k + 2) = -(1 / 2) * (∑' k, cc (k + 1) + ∑' k, cc k) := by
    rw [← s1.tsum_add s0, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← cc_rec k]; ring
  have h3 : ∑' k, cc (k + 1) = ∑' k, cc k - 1 := by
    have := s0.sum_add_tsum_nat_add 1
    rw [sum_range_one, cc_zero] at this
    linarith
  rw [h1, h2, h3, tsum_cc]
  ring

/-! ## The ratios `d_{n-k} / d_n` -/

/-- `d_{n-k} / d_n = 1 + k/(2n) + O(4^k / n²)`. -/
lemma ratio_bound {n : ℕ} (hn : 0 < n) : ∀ k ≤ n, |dd (n - k) / dd n - 1 - k / (2 * n)| ≤ 4 ^ k / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.sub_zero, div_self (dd_pos n).ne']
    simp
  | succ k ih =>
    intro hk
    obtain ⟨j, hj⟩ : ∃ j, n = k + 1 + j := ⟨n - (k + 1), by omega⟩
    have ih := ih (by omega)
    have e1 : n - k = j + 1 := by omega
    have e2 : n - (k + 1) = j := by omega
    rw [e1] at ih
    rw [e2]
    set D := dd n
    have hD : 0 < D := dd_pos n
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hjn : (n : ℝ) = k + 1 + j := by exact_mod_cast hj
    have hrec : dd j / D = dd (j + 1) / D * (1 + 1 / (2 * j + 1)) := by
      have := dd_succ j
      field_simp
      linear_combination -2 * this
    set r := dd (j + 1) / D
    set ε := r - 1 - (k : ℝ) / (2 * n) with hε
    have e3 : dd j / D - 1 - ((k + 1 : ℕ) : ℝ) / (2 * n) =
        ε * (1 + 1 / (2 * j + 1)) + (3 * k + 1) / (2 * n * (2 * j + 1)) := by
      have er : r = ε + 1 + (k : ℝ) / (2 * n) := by rw [hε]; ring
      rw [hrec, er]
      have hjk : (j : ℝ) = n - k - 1 := by linarith
      push_cast
      have h2j : (2 : ℝ) * j + 1 ≠ 0 := by positivity
      field_simp
      rw [hjk]; ring
    rw [e3]
    have b1 : (1 : ℝ) / (2 * j + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have b0 : (0 : ℝ) ≤ 1 / (2 * j + 1) := by positivity
    have b2 : (3 * (k : ℝ) + 1) / (2 * n * (2 * j + 1)) ≤ (3 * k + 1) * (k + 1) / (2 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (n : ℝ) ≤ (k + 1) * (2 * j + 1) := by rw [hjn]; nlinarith [mul_nonneg hk0 hj0]
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ (3 * (k : ℝ) + 1) * (2 * n) by positivity)
      linarith
    have b3 : (3 * (k : ℝ) + 1) * (k + 1) ≤ 4 * 4 ^ k := by
      have h2 : (k : ℝ) + 1 ≤ 2 ^ k := by
        have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
        exact_mod_cast this
      have h3 : 3 * (k : ℝ) + 1 ≤ 4 * 2 ^ k := by linarith
      have e : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
      rw [e]
      have := mul_le_mul h3 h2 (by positivity) (by positivity)
      linarith
    have b4 : (3 * (k : ℝ) + 1) * (k + 1) / (2 * (n : ℝ) ^ 2) ≤ 2 * (4 ^ k / (n : ℝ) ^ 2) := by
      have e : 2 * ((4 : ℝ) ^ k / (n : ℝ) ^ 2) = 4 * 4 ^ k / (2 * (n : ℝ) ^ 2) := by field_simp; norm_num
      rw [e]
      exact div_le_div_of_nonneg_right b3 (by positivity)
    have b5 : 0 ≤ (3 * (k : ℝ) + 1) / (2 * n * (2 * j + 1)) := by positivity
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 + 1 / (2 * j + 1) by linarith), abs_of_nonneg b5]
    have b6 := mul_le_mul ih (show 1 + 1 / (2 * (j : ℝ) + 1) ≤ 2 by linarith) (by linarith) (by positivity)
    have e7 : (4 : ℝ) ^ (k + 1) / (n : ℝ) ^ 2 = 4 * (4 ^ k / (n : ℝ) ^ 2) := by rw [pow_succ]; ring
    rw [e7]
    linarith

/-- `b_n / d_n = e^(-3/4) (1 - 1/(2n)) + O(n⁻²)`. -/
lemma bb_div_dd : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    |bb n / dd n - Real.exp (-(3 / 4)) * (1 - 1 / (2 * n))| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_cc_bound
  refine ⟨2 * K, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set f : ℕ → ℝ := fun k => if k ≤ n then cc k * (dd (n - k) / dd n) else 0 with hf
  have hfs : HasSum f (bb n / dd n) := by
    have h1 : ∑ k ∈ range (n + 1), f k = bb n / dd n := by
      unfold bb
      rw [sum_div, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun k hk => ?_
      rw [hf]
      dsimp only
      rw [if_pos (by rw [mem_range] at hk; omega)]
      ring
    rw [← h1]
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    rw [hf]
    dsimp only
    rw [if_neg (by rw [mem_range] at hk; omega)]
  have hgs : HasSum (fun k : ℕ => cc k * (1 + k / (2 * n))) (Real.exp (-(3 / 4)) * (1 - 1 / (2 * n))) := by
    have h1 := summable_cc.hasSum
    have h2 := summable_kcc.hasSum.mul_right (1 / (2 * (n : ℝ)))
    rw [tsum_cc] at h1
    rw [tsum_kcc] at h2
    have h3 := h1.add h2
    convert h3 using 1
    · funext k; ring
    · ring
  have hd := hfs.sub hgs
  have hbound : ∀ k, ‖f k - cc k * (1 + (k : ℝ) / (2 * n))‖ ≤ K / (n : ℝ) ^ 2 * (1 / 2) ^ k := by
    intro k
    rw [Real.norm_eq_abs]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2k : (k : ℝ) + 1 ≤ 2 ^ k := by
      have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this
    rw [hf]
    dsimp only
    split_ifs with h
    · have e : cc k * (dd (n - k) / dd n) - cc k * (1 + (k : ℝ) / (2 * n)) = cc k * (dd (n - k) / dd n - 1 - k / (2 * n)) := by
        ring
      rw [e, abs_mul]
      refine (mul_le_mul (hK k) (ratio_bound hn k h) (abs_nonneg _) (by positivity)).trans ?_
      have e16 : (16 : ℝ) ^ k = 4 ^ k * 2 ^ k * 2 ^ k := by rw [← mul_pow, ← mul_pow]; norm_num
      have e2 : K / 16 ^ k * (4 ^ k / (n : ℝ) ^ 2) = K / (n : ℝ) ^ 2 * (1 / 2) ^ k * (1 / 2 ^ k) := by
        rw [e16, one_div_pow]; field_simp
      rw [e2]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    · have hkn : (n : ℝ) ≤ k := by exact_mod_cast (not_le.1 h).le
      rw [zero_sub, abs_neg, abs_mul]
      have hq : (k : ℝ) / (2 * n) ≤ k := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hq0 : 0 ≤ (k : ℝ) / (2 * n) := by positivity
      have h1 : |1 + (k : ℝ) / (2 * n)| ≤ 2 ^ k := by
        rw [abs_of_nonneg (by linarith)]; linarith
      refine (mul_le_mul (hK k) h1 (abs_nonneg _) (by positivity)).trans ?_
      have hnk : (n : ℝ) ^ 2 ≤ 4 ^ k := by
        have : (n : ℝ) ≤ 2 ^ k := by linarith
        have := pow_le_pow_left₀ hn0.le this 2
        rwa [← pow_mul, mul_comm k 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
      have e16 : (16 : ℝ) ^ k = 4 ^ k * 2 ^ k * 2 ^ k := by rw [← mul_pow, ← mul_pow]; norm_num
      have e2 : K / 16 ^ k * 2 ^ k = K / 4 ^ k * (1 / 2) ^ k := by
        rw [e16, one_div_pow]; field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK0.le (by positivity) hnk) (by positivity)
  have hgeo : HasSum (fun k : ℕ => K / (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) (K / (n : ℝ) ^ 2 * 2) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (K / (n : ℝ) ^ 2)
    norm_num at this ⊢
    exact this
  have h := tsum_of_norm_bounded hgeo hbound
  rw [hd.tsum_eq, Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  ring

/-! ## The central binomial coefficients -/

/-- `d_n² W_n (2n+1) = 1`. -/
lemma dd_W (n : ℕ) : dd n ^ 2 * (Real.Wallis.W n * (2 * n + 1)) = 1 := by
  induction n with
  | zero => simp [dd, Real.Wallis.W]
  | succ n ih =>
    have h := dd_succ n
    have hd : dd (n + 1) = (n + 1 / 2) * dd n / (n + 1) := by
      rw [eq_div_iff (by positivity)]; exact h
    refine Eq.trans ?_ ih
    rw [hd, Real.Wallis.W_succ]
    push_cast
    field_simp
    ring

/-- `log (π n d_n²)`. -/
def uu (n : ℕ) : ℝ := Real.log (Real.pi * n * dd n ^ 2)

lemma tendsto_uu : Tendsto uu atTop (𝓝 0) := by
  have h1 := Real.Wallis.tendsto_W_nhds_pi_div_two
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) / (2 * n + 1)) atTop (𝓝 (1 / 2)) := by
    have : Tendsto (fun n : ℕ => (1 : ℝ) / (2 + 1 / n)) atTop (𝓝 (1 / (2 + 0))) :=
      tendsto_const_nhds.div (tendsto_one_div_atTop_nhds_zero_nat.const_add 2) (by norm_num)
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h3 := (h2.const_mul Real.pi).div h1 (by positivity)
  have e : Real.pi * (1 / 2) / (Real.pi / 2) = 1 := by field_simp
  rw [e] at h3
  have h4 := (Real.continuousAt_log one_ne_zero).tendsto.comp h3
  rw [Real.log_one] at h4
  refine h4.congr fun n => ?_
  unfold uu
  dsimp only [Function.comp]
  congr 1
  have hW := Real.Wallis.W_pos n
  have h := dd_W n
  simp only [Pi.div_apply]
  rw [div_eq_iff hW.ne']
  have h5 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  linear_combination -(n : ℝ) * h

/-- `log (1+x) - x ∈ [-x², 0]` for `x ≥ 0`. -/
lemma log_one_add_bounds {x : ℝ} (hx : 0 ≤ x) : -x ^ 2 ≤ Real.log (1 + x) - x ∧ Real.log (1 + x) - x ≤ 0 := by
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
  have h3 : x - x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [e, le_div_iff₀ (by linarith)]
    have : 0 ≤ x ^ 3 := by positivity
    linarith [show (x - x ^ 2) * (1 + x) = x - x ^ 3 by ring]
  constructor <;> linarith

/-- `-1/(4n) ≤ log (π n d_n²) ≤ -1/(4n) + 1/(16 n²)`. -/
lemma uu_bounds {n : ℕ} (hn : 0 < n) :
    -(1 / (4 * (n : ℝ))) ≤ uu n ∧ uu n ≤ -(1 / (4 * (n : ℝ))) + 1 / (16 * (n : ℝ) ^ 2) := by
  have hstep : ∀ m : ℕ, 0 < m → 0 ≤ (uu m + 1 / (4 * (m : ℝ))) - (uu (m + 1) + 1 / (4 * ((m + 1 : ℕ) : ℝ))) ∧
      (uu m + 1 / (4 * (m : ℝ))) - (uu (m + 1) + 1 / (4 * ((m + 1 : ℕ) : ℝ))) ≤
        1 / (16 * (m : ℝ) ^ 2) - 1 / (16 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hd := dd_pos m
    have hd' : dd (m + 1) = (m + 1 / 2) * dd m / (m + 1) := by
      rw [eq_div_iff (by positivity)]; exact dd_succ m
    set x : ℝ := 1 / (4 * m * (m + 1)) with hx
    have hx0 : 0 ≤ x := by positivity
    have hu : uu (m + 1) = uu m + Real.log (1 + x) := by
      unfold uu
      have hpi := Real.pi_pos
      rw [← Real.log_mul (by positivity) (by positivity), hd']
      congr 1
      rw [hx]
      push_cast
      field_simp
      ring
    have hxd : x = 1 / (4 * (m : ℝ)) - 1 / (4 * ((m + 1 : ℕ) : ℝ)) := by
      rw [hx]; push_cast; field_simp; ring
    obtain ⟨b1, b2⟩ := log_one_add_bounds hx0
    have hx2 : x ^ 2 ≤ 1 / (16 * (m : ℝ) ^ 2) - 1 / (16 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      have e : 1 / (16 * (m : ℝ) ^ 2) - 1 / (16 * ((m + 1 : ℕ) : ℝ) ^ 2) = (2 * m + 1) * x ^ 2 := by
        rw [hx]; push_cast; field_simp; ring
      rw [e]
      have : 0 ≤ 2 * (m : ℝ) * x ^ 2 := by positivity
      linarith
    rw [hu]
    constructor <;> linarith
  have hsum : ∀ j : ℕ, 0 ≤ (uu n + 1 / (4 * (n : ℝ))) - (uu (n + j) + 1 / (4 * ((n + j : ℕ) : ℝ))) ∧
      (uu n + 1 / (4 * (n : ℝ))) - (uu (n + j) + 1 / (4 * ((n + j : ℕ) : ℝ))) ≤
        1 / (16 * (n : ℝ) ^ 2) - 1 / (16 * ((n + j : ℕ) : ℝ) ^ 2) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hstep (n + j) (by omega)
      rw [← add_assoc n j 1]
      constructor <;> linarith [ih.1, ih.2, h.1, h.2]
  have hadd : Tendsto (fun j : ℕ => n + j) atTop atTop := tendsto_atTop_mono (fun j => by simp) tendsto_id
  have t1 : Tendsto (fun j : ℕ => (uu n + 1 / (4 * (n : ℝ))) - (uu (n + j) + 1 / (4 * ((n + j : ℕ) : ℝ)))) atTop
      (𝓝 (uu n + 1 / (4 * (n : ℝ)))) := by
    have a1 : Tendsto (fun m : ℕ => uu m + 1 / (4 * (m : ℝ))) atTop (𝓝 (0 + 0)) := by
      refine tendsto_uu.add ?_
      have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4)
      rw [mul_zero] at this
      refine this.congr fun m => ?_
      rw [one_div_mul_one_div]
    have a2 := (a1.comp hadd).const_sub (uu n + 1 / (4 * (n : ℝ)))
    rw [add_zero, sub_zero] at a2
    exact a2
  have r1 := ge_of_tendsto' t1 fun j => (hsum j).1
  have r2 := le_of_tendsto' t1 fun j => ((hsum j).2.trans (sub_le_self _ (by positivity)) :
    _ ≤ 1 / (16 * (n : ℝ) ^ 2))
  constructor <;> linarith

end

end TwoFactorizations.TFC

namespace TwoFactorizations

open Finset Filter TFC

/-- **The number of 2-factors of `K_N`**: `(N-1)! (N/π)^(1/2) e^(-3/4) exp (-5/(8N) + O(N⁻²))`. -/
theorem twoFactorCount : TwoFactorCount := by
  obtain ⟨C, hC0, hC⟩ := bb_div_dd
  set E : ℝ := Real.exp (3 / 4) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set c : ℝ := C * E with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c + 2 * (1 / 2 + c) ^ 2 + 1 / 32, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (⌈2 * (1 / 2 + c)⌉₊)] with N hN1 hN2
  have hN : 0 < N := hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNc : 2 * (1 / 2 + c) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN2)
  have hd := dd_pos N
  have hpi := Real.pi_pos
  -- `y = b_N e^(3/4) / d_N - 1`
  set y : ℝ := bb N / dd N * E - 1 with hy
  have hy1 : |y + 1 / (2 * N)| ≤ c / (N : ℝ) ^ 2 := by
    have h := hC N hN
    have e : y + 1 / (2 * N) = (bb N / dd N - Real.exp (-(3 / 4)) * (1 - 1 / (2 * N))) * E := by
      have : Real.exp (-(3 / 4)) * E = 1 := by rw [hE, ← Real.exp_add]; norm_num
      rw [hy]
      linear_combination (1 - 1 / (2 * (N : ℝ))) * this
    rw [e, abs_mul, abs_of_pos hE0, hc]
    calc _ ≤ C / (N : ℝ) ^ 2 * E := mul_le_mul_of_nonneg_right h hE0.le
      _ = _ := by ring
  have hy2 : |y| ≤ (1 / 2 + c) / N := by
    have a1 : c / (N : ℝ) ^ 2 ≤ c / N :=
      div_le_div_of_nonneg_left hc0.le hN0 (le_self_pow₀ hN1' (by norm_num))
    have a2 : (1 / 2 + c) / N = 1 / (2 * N) + c / (N : ℝ) := by field_simp
    have a3 : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
    rw [abs_le] at hy1 ⊢
    constructor <;> linarith [hy1.1, hy1.2]
  have hy3 : |y| ≤ 1 / 2 := by
    refine hy2.trans ?_
    rw [div_le_iff₀ hN0]; linarith
  have hy4 : -(1 / 2) ≤ y := (abs_le.1 hy3).1
  have hlog : |Real.log (1 + y) - y| ≤ 2 * ((1 / 2 + c) / N) ^ 2 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + y by linarith)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + y by linarith)
    have h3 : y - 2 * y ^ 2 ≤ 1 - (1 + y)⁻¹ := by
      have e : 1 - (1 + y)⁻¹ = y / (1 + y) := by
        have : 1 + y ≠ 0 := by linarith
        field_simp; ring
      rw [e, le_div_iff₀ (by linarith)]
      have : 0 ≤ y ^ 2 * (1 + 2 * y) := mul_nonneg (sq_nonneg y) (by linarith)
      linarith [show (y - 2 * y ^ 2) * (1 + y) = y - y ^ 2 * (1 + 2 * y) by ring]
    have h4 : y ^ 2 ≤ ((1 / 2 + c) / N) ^ 2 := by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy2 2
    rw [abs_le]
    constructor <;> linarith [sq_nonneg y]
  -- the exact formula
  have hform : (numTwoFactors N : ℝ) / (((N - 1).factorial : ℝ) * √((N : ℝ) / Real.pi) * Real.exp (-(3 / 4))) =
      (1 + y) * √(Real.pi * N * dd N ^ 2) := by
    rw [numTwoFactors_eq_tc, tc_eq]
    have hf : (N.factorial : ℝ) = N * (N - 1).factorial := by
      exact_mod_cast (Nat.mul_factorial_pred hN.ne').symm
    have hfp : (0 : ℝ) < (N - 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hs1 : √(Real.pi * N * dd N ^ 2) = √(Real.pi * N) * dd N := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hd.le]
    have hs2 : √((N : ℝ) / Real.pi) * √(Real.pi * N) = N := by
      rw [← Real.sqrt_mul (by positivity), show (N : ℝ) / Real.pi * (Real.pi * N) = N ^ 2 by field_simp, Real.sqrt_sq hN0.le]
    have hs3 : 0 < √((N : ℝ) / Real.pi) := Real.sqrt_pos.2 (by positivity)
    have he : Real.exp (-(3 / 4)) * E = 1 := by rw [hE, ← Real.exp_add]; norm_num
    rw [div_eq_iff (by positivity), hs1, hf, hy]
    have h1 : 1 + (bb N / dd N * E - 1) = bb N / dd N * E := by ring
    rw [h1]
    calc (N : ℝ) * (N - 1).factorial * bb N = (√((N : ℝ) / Real.pi) * √(Real.pi * N)) * (N - 1).factorial * bb N *
          (Real.exp (-(3 / 4)) * E) := by rw [hs2, he, mul_one]
      _ = _ := by field_simp
  have hpos1 : 0 < 1 + y := by linarith
  have hpos2 : 0 < Real.pi * N * dd N ^ 2 := by positivity
  rw [hform, Real.log_mul hpos1.ne' (Real.sqrt_pos.2 hpos2).ne', Real.log_sqrt hpos2.le]
  change |Real.log (1 + y) + uu N / 2 + 5 / (8 * N)| ≤ _
  obtain ⟨u1, u2⟩ := uu_bounds hN
  have e0 : (c + 2 * (1 / 2 + c) ^ 2 + 1 / 32) / (N : ℝ) ^ 2 =
      c / (N : ℝ) ^ 2 + 2 * ((1 / 2 + c) / N) ^ 2 + 1 / (16 * (N : ℝ) ^ 2) / 2 := by
    field_simp; ring
  have e1 : 5 / (8 * (N : ℝ)) = 1 / (2 * N) + 1 / (4 * N) / 2 := by field_simp; norm_num
  have e2 : 0 ≤ 1 / (16 * (N : ℝ) ^ 2) := by positivity
  rw [e0, e1]
  rw [abs_le] at hy1 hlog ⊢
  constructor <;> linarith [hy1.1, hy1.2, hlog.1, hlog.2]

end TwoFactorizations
