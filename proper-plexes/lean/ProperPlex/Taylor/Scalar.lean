module

public import ProperPlex.Stein.Positivity

@[expose] public section

namespace ProperPlex.Central
open Finset Complex

noncomputable section

open Stein
variable {m : ℕ} {p t : Fin m → ℝ} {a b c u v T : ℝ} {z : ℂ}

def evenPart (a : ℝ) := 1 - a^2/2 + a^4/24

theorem char_fourth (ha : |a| ≤ 1) :
    ‖Box.char a - ((evenPart a : ℂ) + ((a - a^3/6 : ℝ) : ℂ) * I)‖ ≤ |a|^5 := by
  have hn : ‖(a : ℂ)*I‖ = |a| := by simp
  have hu := Complex.exp_bound (hn.trans_le ha) (by decide : 0 < 5)
  have he : (∑ j ∈ range 5, ((a : ℂ)*I)^j / j.factorial) =
      (evenPart a : ℂ) + ((a - a^3/6 : ℝ) : ℂ)*I := by
    have h₃ : I^3 = -I := by rw [pow_succ,I_sq,neg_one_mul]
    have h₄ : I^4 = 1 := by rw [pow_succ,h₃,neg_mul,I_mul_I,neg_neg]
    norm_num [Finset.sum_range_succ,Nat.factorial,evenPart,mul_pow,I_sq,h₃,h₄]
    ring
  rw [he,hn] at hu
  apply hu.trans
  rw [← mul_one (|a|^5)] at *
  norm_num [Nat.factorial]
  nlinarith only [show 0 ≤ |a|^5 by positivity]

theorem evenPart_bounds (ha : |a| ≤ T) (ht : T ≤ 1) :
    1 - T^2 ≤ evenPart a ∧ evenPart a ≤ 1 := by
  have hs : a^2 ≤ T^2 := sq_le_sq.mpr (ha.trans (le_abs_self _))
  have hu : a^2 ≤ 1 := by simpa using sq_le_sq.mpr ((ha.trans ht).trans (le_abs_self _))
  have hv : a^4 ≤ a^2 := by nlinarith only [mul_le_of_le_one_right (sq_nonneg a) hu]
  unfold evenPart
  constructor <;> nlinarith only [hs,hv,sq_nonneg a,show 0 ≤ a^4 by positivity]

theorem char_residual (hc : |c| ≤ 1) :
    ‖Box.char c - 1 - c * I‖ ≤ |c|^2 := by
  have hn : ‖(c : ℂ)*I‖ = |c| := by simp
  exact (Complex.norm_exp_sub_one_sub_id_le (hn.trans_le hc)).trans_eq (by rw [hn])

end

end ProperPlex.Central
