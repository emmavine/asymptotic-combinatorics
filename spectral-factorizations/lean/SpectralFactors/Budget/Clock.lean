module

public import SpectralFactors.Tests.Blocks

@[expose] public section

/-! Polynomial budgets for families of tests. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Budget

variable {P : FinProd} {r : ℝ}

/-- Upper bounds used across a family of graph restrictions. -/
def base (d : ℕ) : ℝ := d+1

def rate (d : ℕ) := 1 / base d ^ 20

def fee (d : ℕ) := 1 / base d ^ 50

def time (d : ℕ) := 100 * log (base d)

variable {d : ℕ}

lemma base_one (d : ℕ) : 1 ≤ base d := by unfold base; simp

lemma base_pos (d : ℕ) : 0 < base d := zero_lt_one.trans_le (base_one d)

lemma base_two (hd : 1 ≤ d) : 2 ≤ base d := by
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold base; linarith

lemma le_base (d : ℕ) : (d:ℝ) ≤ base d := by unfold base; linarith

lemma fee_pos (d : ℕ) : 0 < fee d := by
  have := base_pos d
  unfold fee; positivity

lemma rate_pos (d : ℕ) : 0 < rate d := by
  have := base_pos d
  unfold rate; positivity

lemma fee_le_one (d : ℕ) : fee d ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ (base_one d))

lemma rate_le_one (d : ℕ) : rate d ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ (base_one d))

lemma time_ge (hd : 1 ≤ d) : 1 ≤ time d := by
  have hx := Real.log_le_log (by norm_num) (base_two hd)
  unfold time
  linarith [Real.log_two_gt_d9]

lemma exp_time (d : ℕ) : exp (-time d) = 1 / base d ^ 100 := by
  rw [time,exp_neg,inv_eq_one_div,show (100:ℝ) = ((100:ℕ):ℝ) by norm_num,
    exp_nat_mul,exp_log (base_pos d)]

lemma poly {x : ℝ} (hx : 2 ≤ x) {a b : ℕ} (hab : a < b) :
    2*x^a ≤ x^b := by
  have hx' : 1 ≤ x := by linarith
  calc
    _ ≤ x * x^a := mul_le_mul_of_nonneg_right hx (pow_nonneg (by linarith) _)
    _ = x^(a+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hx' hab

lemma cost (hd : 1 ≤ d) : 2 * (base d^10 * exp (-time d)) ≤ fee d := by
  have hz := base_pos d
  rw [exp_time,fee]
  field_simp
  have he := poly (base_two hd) (show 0 < 40 by decide)
  linarith only [he]

lemma pay (hd : 1 ≤ d) : 2 * rate d * base d^2 ≤ 1 := by
  have hz := base_pos d
  unfold rate
  field_simp
  have he := poly (base_two hd) (show 2 < 20 by decide)
  have he' := poly (base_two hd) (show 0 < 18 by decide)
  linarith only [he,he']

lemma fee_weight (d : ℕ) : base d^30 * fee d = rate d := by
  have hz := base_pos d
  unfold fee rate
  field_simp

lemma global_pay (hd : 1 ≤ d) (n : ℕ) :
    2 * rate d * n ≤ time d + n / base d^10 := by
  have h₁ : 2 * rate d ≤ 1 / base d^10 := by
    have hz := base_pos d
    unfold rate
    field_simp
    have he := poly (base_two hd) (show 0 < 10 by decide)
    linarith only [he]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg n)
  rw [div_mul_eq_mul_div,one_mul] at h₂
  exact h₂.trans (le_add_of_nonneg_left (by linarith [time_ge hd]))

lemma amend (hd : 1 ≤ d) :
    4 * base d ^ 9 * exp (-(2 * time d)) ≤ 1 := by
  have ht := time_ge hd
  have he := exp_le_exp.mpr (by linarith : -(2*time d) ≤ -time d)
  have hz := base_pos d
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4 * base d ^ 9)).trans
  rw [exp_time]
  have hp := poly (base_two hd) (show 9 < 10 by decide)
  have hq := poly (base_two hd) (show 10 < 100 by decide)
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  linarith only [hp,hq]

end Budget

end

end SpectralFactors
