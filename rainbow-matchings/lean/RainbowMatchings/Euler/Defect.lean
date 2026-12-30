module

public import RainbowMatchings.Euler.Testing
public import RainbowMatchings.Orders.Data

@[expose] public section

/-! A uniform defect bound before and after the end of the coefficient window. -/

namespace RainbowMatchings.Euler

open Finset
open scoped BigOperators Classical

noncomputable section

variable {h L : ℕ} {C R : ℝ} {f w : ℕ → ℝ}

open Equation

def errorCost (h : ℕ) (C : ℝ) : ℝ :=
  C + ((4*h+2:ℕ):ℝ) * C * (C * 16^(4*h+2))

lemma errorCost_ge (h : ℕ) (hc : 0 ≤ C) : C ≤ errorCost h C := by
  unfold errorCost
  exact le_add_of_nonneg_right (by positivity)

lemma errorCost_nonneg (h : ℕ) (hc : 0 ≤ C) : 0 ≤ errorCost h C :=
  hc.trans (errorCost_ge h hc)

variable (d : Orders.Data h L C R f w)
include d

lemma cut_bound (j : ℕ) : |cut L f j| ≤ C * (1/16:ℝ)^j := by
  have hc : 0 ≤ C := zero_le_one.trans d.big
  rw [cut]
  split
  · exact d.cap j ‹_›
  · rw [abs_zero]
    positivity

lemma back_bound (j i : ℕ) (hi : i < 4*h+2) :
    |back (cut L f) i j| ≤ C * 16^(4*h+2) * (1/16:ℝ)^j := by
  have hc : 0 ≤ C := zero_le_one.trans d.big
  rw [back]
  split
  · rename_i hij
    apply (cut_bound d _).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    calc
      _ = (16:ℝ)^i * (1/16:ℝ)^j := by
        conv_rhs => rhs; rw [← Nat.add_sub_of_le hij, pow_add]
        rw [← mul_assoc, ← mul_pow]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi.le)
        (by positivity)
  · rw [abs_zero]
    positivity

lemma before_end (j : ℕ) (hj : j < L) :
    |residual h w (cut L f) j| ≤ errorCost h C * (1/4:ℝ)^j * R := by
  have hc : 0 ≤ C := zero_le_one.trans d.big
  have hr := d.pos
  have he : residual h w (cut L f) j = residual h w f j := by
    have hcut (i : ℕ) : j-i ≤ L := by omega
    simp only [residual, back, cut, if_pos (show j+1 ≤ L by omega),
      hcut, if_true]
  rw [he]
  refine (d.approx j hj.le).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul (errorCost_ge h hc)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (errorCost_nonneg h hc)) hr

lemma after_end (j : ℕ) (hj : L ≤ j) :
    |residual h w (cut L f) j| ≤ errorCost h C * (1/4:ℝ)^j * R := by
  have hc : 0 ≤ C := zero_le_one.trans d.big
  have ht : (1/16:ℝ)^j ≤ (1/4:ℝ)^j * R := by
    rw [show (1/16:ℝ) = 1/4*(1/4) by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_left (d.late j hj) (by positivity)
  have he : cut L f (j+1) = 0 := if_neg (by omega)
  rw [residual, he, mul_zero, zero_sub, abs_neg]
  calc
    _ ≤ ∑ _i ∈ range (4*h+2), C * (C * 16^(4*h+2) * (1/16:ℝ)^j) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      rw [abs_mul]
      exact mul_le_mul (d.bounded i (mem_range.mp hi)) (back_bound d j i (mem_range.mp hi))
        (abs_nonneg _) hc
    _ ≤ errorCost h C * (1/16:ℝ)^j := by
      rw [sum_const, card_range, nsmul_eq_mul, errorCost]
      linarith only [show 0 ≤ C * (1/16:ℝ)^j by positivity]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (errorCost_nonneg h hc)

theorem residual_bound (j : ℕ) :
    |residual h w (cut L f) j| ≤ errorCost h C * (1/4:ℝ)^j * R := by
  rcases lt_or_ge j L with hj | hj
  · exact before_end d j hj
  · exact after_end d j hj

theorem test_bound (v : ℕ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hv : ∀ j, |v j| ≤ W * (2:ℝ)^j) :
    |test h L w f v| ≤ 2 * errorCost h C * W * R := by
  have hc := errorCost_nonneg h (zero_le_one.trans d.big)
  have hr := d.pos
  rw [show 2 * errorCost h C * W * R = (errorCost h C * W * R) * 2 by ring]
  refine sum_bound (by positivity) fun j _ => ?_
  rw [abs_mul]
  refine (mul_le_mul (residual_bound d j) (hv j) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show (1/2:ℝ) = 1/4*2 by norm_num, mul_pow]
  ring

lemma ode {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |Equation.slope L f x - logSlope h w x * B L f x| ≤ 2 * errorCost h C * R := by
  have ht := test_bound d (fun j => x^j) zero_le_one (by
    intro j
    rw [abs_pow, abs_of_nonneg hx.1, one_mul]
    exact pow_le_pow_left₀ hx.1 (hx.2.trans (by norm_num)) j)
  rw [power_test, mul_one] at ht
  exact ht

end

end RainbowMatchings.Euler
