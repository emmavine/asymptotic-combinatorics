module

public import PerfectCovers.Rigidity.Statement

@[expose] public section

/-! A global quadratic majorant for the negative exponential. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

def majorant (x : ℝ) : ℝ := 1 - 11*x/16 + 3*x^2/20

theorem exp_bound (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ majorant x := by
  have hp : 0 ≤ majorant x := by
    unfold majorant
    nlinarith [sq_nonneg (24*x-55)]
  have he : (1+x/4)^4 ≤ Real.exp x := by
    have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 1+x/4 by positivity)
      (show 1+x/4 ≤ Real.exp (x/4) by linarith [Real.add_one_le_exp (x/4)]) 4
    rw [← Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*(x/4)=x by norm_num; ring] at hh
    exact hh
  have ha : 0 ≤ 2508*(x-2)^2 + 2528*x - 3632 := by
    nlinarith [sq_nonneg (2*x-3),sq_nonneg (4*x-1)]
  have hb : 0 ≤ (1044*x+185*x^2+12*x^3)*(x-2)^2 := by positivity
  have hd : 20480*((1+x/4)^4*majorant x-1) =
      x*((2508*(x-2)^2 + 2528*x - 3632)+(1044*x+185*x^2+12*x^3)*(x-2)^2) := by
    unfold majorant
    ring
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact le_trans (by linarith only [hd,mul_nonneg hx (add_nonneg ha hb)])
    (mul_le_mul_of_nonneg_right he hp)

theorem second_moment_bound (R V S : ℝ) (hV : V ≤ 3) (hv : 0 ≤ V)
    (hr : 98/100 + (17/100)*V ≤ R) (hR : R ≤ 3/2)
    (hS : S ≤ R/100 + (3/8)*V) : majorant R + (3/20)*S ≤ 1/2 := by
  have hl : 98/100 ≤ R := by linarith
  have h := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hR)
  unfold majorant
  linarith

end

end PerfectCovers.Rigidity
