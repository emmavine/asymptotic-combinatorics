module

public import PerfectCovers.Holes.Normalization

@[expose] public section

/-! Changing the factorial normalization for a bounded set of prescribed cells. -/

namespace PerfectCovers.Holes

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n r b : ℕ}

theorem factorial_power (hn : 2*r ≤ n) :
    ((n-r).factorial : ℝ) * (n:ℝ)^r ≤ (2:ℝ)^r * n.factorial := by
  suffices hh : (n-r).factorial * n^r ≤ 2^r * n.factorial by exact_mod_cast hh
  have hr : r ≤ n := by omega
  calc
    _ ≤ (n-r).factorial * (2 * (n+1-r))^r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^r * ((n-r).factorial * (n+1-r)^r) := by rw [mul_pow]; ring
    _ ≤ 2^r * ((n-r).factorial * n.descFactorial r) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n r))
    _ = _ := by rw [Nat.factorial_mul_descFactorial hr]

theorem square_factorial (hn : 2*b+1 ≤ n) (hr : r ≤ b) :
    (((n-r).factorial : ℝ) * (n:ℝ)^r)^2 ≤ (4:ℝ)^b * (n.factorial:ℝ)^2 := by
  have hu : ((2:ℝ)^r)^2 = (4:ℝ)^r := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have he := pow_le_pow_left₀ (by positivity)
    (factorial_power (n := n) (r := r) (by omega)) 2
  rw [mul_pow ((2:ℝ)^r),hu] at he
  exact he.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (sq_nonneg _))

theorem compare_set : CompareSet := by
  intro C hC b n r hn hr
  have hp : 0 < n := by omega
  have he : Real.exp (1/2) * Real.exp (-(1:ℝ)/2) = 1 := by
    rw [← Real.exp_add,show (1:ℝ)/2 + -1/2 = 0 by ring,Real.exp_zero]
  have hw : (n:ℝ)^n = (n:ℝ)^(n-r) * (n:ℝ)^r := by
    rw [← pow_add,Nat.sub_add_cancel (show r ≤ n by omega)]
  calc
    _ = C * n * (((n-r).factorial:ℝ) * (n:ℝ)^r)^2 / ((n:ℝ)^r * (n:ℝ)^n) := by
      rw [hw]
      field_simp
    _ ≤ C * n * ((4:ℝ)^b * (n.factorial:ℝ)^2) / ((n:ℝ)^r * (n:ℝ)^n) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (square_factorial hn hr) (by positivity)) (by positivity)
    _ = _ := by
      rw [latinTop,perfect_factor hp]
      conv_lhs => rw [← mul_one (C * n * _ / _),← he]
      ring

end

end PerfectCovers.Holes
