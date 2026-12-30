module

public import NearTransversals.PrincipalComparison
public import NearTransversals.Truncation

@[expose] public section

/-! Uniform summation of a constant sector with either one or three blocks. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {B X Ω : Type*} [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] [Fintype Ω]
variable {n k j J : ℕ} {a b α ε : ℝ} {p : Ω → ℝ} {A : Ω → Finset (B × X)} {s : Savings}

def constantCost (s : Savings) (α : ℝ) :=
  288*s.overhead + 6*envelope/α + equationCost

theorem constantCost_pos (s : Savings) (ha : 0 < α) : 0 < constantCost s α := by
  have hh := s.overhead_pos
  have he := envelope_pos
  unfold constantCost equationCost
  positivity

theorem RowSource.replacement (h : RowSource n p A a b) (hs : s.Fits α ε) (he : 0 ≤ ε)
    (hk : k ≤ n) (ht : (J:ℝ) ≤ 3*α*n) :
    ‖wordSum n p A k J -
      (∑ j ∈ range (k+1), if j ≤ J then coeff (push p A) k j else 0)‖ ≤ 288*s.overhead/n := by
  rw [wordSum,← sum_sub_distrib]
  have ho := s.overhead_pos
  have hb := mul_le_mul_of_nonneg_left (half_sum (k+1))
    (show (0:ℝ) ≤ 144*s.overhead/n by positivity)
  rw [mul_sum] at hb
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj => ?_).trans (hb.trans_eq (by ring)))
  split
  · exact h.compare hs he (Nat.le_of_lt_succ (mem_range.mp hj)) hk
      ((Nat.cast_le.mpr ‹j ≤ J›).trans ht)
  · rw [sub_self,norm_zero]
    positivity

theorem RowSource.estimate (h : RowSource n p A a b) (hs : s.Fits α ε) (ha : 0 < α)
    (he : 0 ≤ ε) (hk : k ≤ n) (ht : (J:ℝ) ≤ 3*α*n) (hj : α*n ≤ 3*(J+1:ℝ)) :
    ‖wordSum n p A k J - (Real.exp (linearRate n k a - quadraticRate n k b / 2):ℂ)‖ ≤
      constantCost s α / n := by
  have hb := h.replacement hs he hk ht
  have hc := h.main.truncate hk ha hj
  have hd := h.main.solution hk
  rw [constantCost,add_div,add_div]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb hc)) hd)

end

end NearTransversals.Reveal
