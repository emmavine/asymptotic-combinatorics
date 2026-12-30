module

public import Mathlib

@[expose] public section

/-! Polynomial remainders for large losses. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Envelope

variable {d n j : ℕ} {a B x y t : ℝ}

def rate (n : ℕ) (t : ℝ) : ℝ :=
  exp (-(n:ℝ)*t) + 1/(n:ℝ)^2

def price (d : ℕ) (B : ℝ) : ℝ :=
  exp (B^2) + (32*(d:ℝ))^4

theorem rate_pos (n : ℕ) (t : ℝ) : 0 < rate n t := by unfold rate; positivity

theorem price_one (d : ℕ) (B : ℝ) : 1 ≤ price d B :=
  (one_le_exp_iff.mpr (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem rate_mono (n : ℕ) (h : x ≤ y) : rate n y ≤ rate n x :=
  add_le_add_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by simp))) _

theorem large_loss (hd : 0 < d) (hn : 0 < n) (hx : √(n:ℝ) ≤ x) :
    exp (-x/(8*d)) ≤ (32*(d:ℝ))^4/(n:ℝ)^2 := by
  let z := x/(32*(d:ℝ))
  have hz : √(n:ℝ) ≤ 32*d * exp z := by
    refine hx.trans ?_
    rw [mul_comm,← div_le_iff₀ (by positivity)]
    exact le_trans (by linarith : z ≤ z+1) (add_one_le_exp z)
  have he := pow_le_pow_left₀ (sqrt_nonneg _) hz 4
  rw [mul_pow,show (√(n:ℝ))^4 = (n:ℝ)^2 by
    rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt (by positivity)]] at he
  rw [show -x/(8*d) = -(4*z) by unfold z; ring,exp_neg,
    show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,exp_nat_mul,← one_div,div_le_div_iff₀
      (by positivity) (by positivity),one_mul]
  exact he

theorem fixed_loss (ht : 0 < t) (hn : 0 < n) :
    rate n t ≤ ((2/t)^2+1)/(n:ℝ)^2 := by
  have he : (n:ℝ) ≤ (2/t) * exp (n*t/2) := by
    have hh := add_one_le_exp (n*t/2)
    rw [div_mul_eq_mul_div,le_div_iff₀ ht]
    linarith
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) he 2
  rw [mul_pow,← exp_nat_mul,show ((2:ℕ):ℝ)*(n*t/2) = n*t by push_cast; ring] at hh
  rw [rate,add_div,neg_mul,exp_neg,← one_div]
  exact add_le_add_left ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by simpa only [one_mul] using hh)) _

end Envelope

end

end PositivePermanents
