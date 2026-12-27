module

public import LatinSeq.Counting.Few

@[expose] public section

/-!
# The scale `a = n^(1/200)`

`b = ⌊a⌋`, and every fixed power `a^p / n`, `p ≤ 199`, is at most `1/a`.
-/

namespace LatinSeq.Counting

open Finset Filter LatinSeq
open scoped Topology

noncomputable section

def As (n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / 200)

lemma As_nonneg (n : ℕ) : 0 ≤ As n := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma As_pow (n : ℕ) : As n ^ 200 = (n : ℝ) := by
  unfold As
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

lemma As_pow_twenty (n : ℕ) : As n ^ 20 = (n : ℝ) ^ (1 / 10 : ℝ) := by
  unfold As
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

lemma tendsto_As : Tendsto As atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp tendsto_natCast_atTop_atTop

lemma bsize_le_As (n : ℕ) : (bsize n : ℝ) ≤ As n := Nat.floor_le (As_nonneg n)

lemma ev_const_div (c : ℝ) {σ : ℝ} (hσ : 0 < σ) : ∀ᶠ n in atTop, c / As n ≤ σ :=
  (tendsto_As.const_div_atTop c).eventually_le_const hσ

/-- A power of `a` over `n` is at most `1/a`. -/
lemma pow_div_le {n p : ℕ} {c : ℝ} (hc : 0 ≤ c) (ha : 1 ≤ As n) (hp : p ≤ 199) :
    c * As n ^ p / n ≤ c / As n := by
  have h0 : 0 < As n := by linarith
  rw [← As_pow n, div_le_div_iff₀ (by positivity) h0, mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) hc

/-- `c a^p ≤ n` for `n` large. -/
lemma ev_pow_le (c : ℝ) {p : ℕ} (hp : p ≤ 199) : ∀ᶠ n : ℕ in atTop, c * As n ^ p ≤ n := by
  filter_upwards [tendsto_As.eventually_ge_atTop (max c 1)] with n h
  have h1 : 1 ≤ As n := (le_max_right _ _).trans h
  have h0 : 0 < As n := by linarith
  rw [← As_pow n]
  calc c * As n ^ p ≤ As n * As n ^ p := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h) (by positivity)
    _ = As n ^ (p + 1) := by ring
    _ ≤ As n ^ 200 := pow_le_pow_right₀ h1 (by omega)

/-- The error of `k ≤ m b` rows: `k · er n (m b) ≤ 9 m² (m+1) a³ / n`. -/
lemma mul_er_le {n k m : ℕ} (hn : 0 < n) (hk : k ≤ m * bsize n) (ha : 1 ≤ As n) :
    (k : ℝ) * er n (m * bsize n) ≤ 9 * (m : ℝ) ^ 2 * (m + 1) * As n ^ 3 / n := by
  have hb := bsize_le_As n
  have hK : ((m * bsize n : ℕ) : ℝ) ≤ m * As n := by
    push_cast; exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
  have hK1 : ((m * bsize n : ℕ) : ℝ) + 1 ≤ (m + 1) * As n := by linarith
  have hk' : (k : ℝ) ≤ m * As n := le_trans (by exact_mod_cast hk) hK
  have h0 := As_nonneg n
  unfold er
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 := mul_le_mul hK hK1 (by positivity) (by positivity)
  have h2 := mul_le_mul hk' h1 (by positivity) (by positivity)
  linarith

lemma ev_er_le (m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ n in atTop, ∀ k ≤ m * bsize n, (k : ℝ) * er n (m * bsize n) ≤ σ := by
  filter_upwards [ev_const_div (9 * (m : ℝ) ^ 2 * (m + 1)) hσ, tendsto_As.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n h1 h2 hn k hk
  exact (mul_er_le hn hk h2).trans ((pow_div_le (by positivity) h2 (by norm_num)).trans h1)

end

end LatinSeq.Counting
