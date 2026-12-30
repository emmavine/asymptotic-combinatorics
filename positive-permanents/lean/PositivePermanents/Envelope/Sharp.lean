module

public import PositivePermanents.Envelope.Decay

@[expose] public section

/-! Retaining the full exponential rate at unit scale. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Envelope

variable {d n j : ℕ} {a B x y t : ℝ}

theorem power (hx : 0 ≤ x) (m : ℕ) :
    x^m ≤ exp ((m:ℝ)*(x-1)) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hx (by linarith [add_one_le_exp (x-1)]) _

theorem half_exp : exp (1/2) ≤ 2 := by
  rw [← neg_neg ((1:ℝ)/2),exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith [add_one_le_exp (-(1/2))]

theorem low (hn : 0 < n) (hj : j ≤ n) (hx : 3/4 ≤ x) (hB : 0 ≤ B)
    (ha : a ≤ B*√((j:ℝ)/n)*((n:ℝ)*(1-x)))
    (hs : (n:ℝ)*(1-x) ≤ √(n:ℝ)) :
    x^(n-j)*exp a ≤ exp (B^2) * exp (-(n:ℝ)*(1-x)) * 2^j := by
  have he : a ≤ B^2+(j:ℝ)/4 := by
    refine (ha.trans (mul_le_mul_of_nonneg_left hs (by positivity))).trans ?_
    rw [mul_assoc, ← sqrt_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) j),sq_nonneg (B-√(j:ℝ)/2)]
  refine (mul_le_mul_of_nonneg_right (power (by linarith : 0 ≤ x) (n-j))
    (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le half_exp j) (by positivity))
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp,Nat.cast_sub hj]
  linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) j)]

theorem sharp (hd : 0 < d) (hn : 0 < n) (hj : j ≤ n) (hx : 3/4 ≤ x) (hB : 0 ≤ B)
    (ha : a ≤ B*√((j:ℝ)/n)*((n:ℝ)*(1-x)))
    (hu : x^(n-j)*exp a ≤ exp (-((n:ℝ)*(1-x))/(8*d))) :
    x^(n-j)*exp a ≤ price d B * rate n (1-x) * 2^j := by
  rcases le_total ((n:ℝ)*(1-x)) (√(n:ℝ)) with hs | hs
  · exact (low hn hj hx hB ha hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right
        (by positivity)) (exp_pos _).le (by unfold price; positivity)) (by positivity))
  · refine (hu.trans (large_loss hd hn hs)).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right
      (mul_nonneg (zero_le_one.trans (price_one _ _)) (rate_pos _ _).le)
      (one_le_pow₀ (by norm_num)))
    rw [← mul_one_div]
    exact mul_le_mul (le_add_of_nonneg_left (exp_pos _).le)
      (le_add_of_nonneg_left (exp_pos _).le) (by positivity) (zero_le_one.trans (price_one _ _))

end Envelope

end

end PositivePermanents
