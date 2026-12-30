module

public import RainbowMatchings.Factors.Errors

@[expose] public section

/-! Summing the finite population error against the signed coefficients. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Equation Solution

namespace Factors

variable {L n j d : ℕ} {a g C R : ℝ} {f : ℕ → ℝ}

def total (L n : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range (L+1), D n j * f j

theorem leading_bound (h : Data L a g C R f) (hl : 16*L ≤ n) :
    |total L n f - B L f 1| ≤ 4*C/n := by
  have hc := h.lower
  rw [total,B,moment,← sum_sub_distrib,show 4*C/n = 2*C/n*2 by ring]
  refine sum_bound (by positivity) fun j hj => ?_
  have hL : j ≤ L := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [one_pow,mul_one,← sub_one_mul,abs_mul]
  refine (mul_le_mul (first (by omega : 16*j ≤ n)) (h.cap j hL)
    (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ ≤ 2*4^j*2^j/(n:ℝ) * (C*(1/16:ℝ)^j) := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (square j)
          (by norm_num)) (by positivity)) (by positivity)) (by positivity)
    _ = _ := by
      rw [show (1/2:ℝ) = 4*2*(1/16) by norm_num,mul_pow,mul_pow]
      ring

theorem moment_eq (L : ℕ) (f : ℕ → ℝ) :
    shiftValue L f = ∑ j ∈ range (L+1), U j * f j := by
  simp only [shiftValue,curvature,Equation.slope,moment,one_pow,mul_one,mul_sum,← sum_add_distrib,
    Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  unfold U
  ring

theorem corrected_bound (h : Data L a g C R f) (hl : 16*L ≤ n) :
    |total L n f - (B L f 1 + 1/n * shiftValue L f)| ≤ 40*C/(n:ℝ)^2 := by
  have hc := h.lower
  rw [total,B,moment,moment_eq,mul_sum,← sum_add_distrib,← sum_sub_distrib,
    show 40*C/(n:ℝ)^2 = 20*C/(n:ℝ)^2*2 by ring]
  refine sum_bound (by positivity) fun j hj => ?_
  have hL : j ≤ L := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [one_pow,mul_one,show D n j * f j - (f j + 1/n*(U j*f j)) =
      (D n j - 1 - U j / n)*f j by ring,abs_mul]
  refine (mul_le_mul (second (by omega : 16*j ≤ n)) (h.cap j hL)
    (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ ≤ 20*4^j*2^j/(n:ℝ)^2 * (C*(1/16:ℝ)^j) := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cube j)
          (by norm_num)) (by positivity)) (by positivity)) (by positivity)
    _ = _ := by
      rw [show (1/2:ℝ) = 4*2*(1/16) by norm_num,mul_pow,mul_pow]
      ring

end Factors

end

end RainbowMatchings
