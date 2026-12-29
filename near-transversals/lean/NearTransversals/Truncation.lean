module

public import NearTransversals.FiniteSolution
public import NearTransversals.MixedSum

@[expose] public section

/-! Error from discarding all degrees beyond a positive fraction of the order. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {k n J : ℕ} {a b α : ℝ} {μ : Finset L → ℝ}

theorem half_tail (J m : ℕ) :
    (∑ j ∈ range m, if j ≤ J then (0:ℝ) else (1/2)^j) ≤ 2*(1/2:ℝ)^J := by
  by_cases hm : m ≤ J
  · rw [sum_eq_zero (fun i hi => if_pos ((mem_range.mp hi).le.trans hm))]
    positivity
  rw [← Nat.add_sub_of_le (le_of_not_ge hm),sum_range_add,
    sum_eq_zero (fun i hi => if_pos (mem_range.mp hi).le),zero_add]
  have hh := mul_le_mul_of_nonneg_right (half_sum (m-J)) (show (0:ℝ) ≤ (1/2:ℝ)^J by positivity)
  rw [sum_mul] at hh
  refine le_trans (sum_le_sum fun i _ => ?_) hh
  split
  · positivity
  · rw [pow_add,mul_comm]

theorem half_cut (ha : 0 < α) (hn : 0 < n) (hj : α*n ≤ 3*(J+1:ℝ)) :
    (1/2:ℝ)^J ≤ 3/α/n := by
  have hh : (J:ℝ)+1 ≤ 2^J := by
    exact_mod_cast (show J+1 ≤ 2^J from Nat.lt_two_pow_self)
  rw [div_pow,one_pow,div_div]
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  nlinarith

theorem SupportLaw.truncate (h : SupportLaw n a b μ) (hk : k ≤ n)
    (ha : 0 < α) (hj : α*n ≤ 3*(J+1:ℝ)) :
    ‖(∑ j ∈ range (k+1), if j ≤ J then coeff μ k j else 0) -
      (∑ j ∈ range (k+1), coeff μ k j)‖ ≤ 6*envelope/α/n := by
  rw [← sum_sub_distrib]
  have he := envelope_pos
  have hb := mul_le_mul_of_nonneg_left (half_tail J (k+1)) he.le
  rw [mul_sum] at hb
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => ?_).trans (hb.trans ?_))
  · split
    · simp
    · rw [zero_sub,norm_neg]
      exact (h.coeff_le k j).trans (h.geometric hk j)
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (half_cut ha h.single.pos hj) (by norm_num : (0:ℝ) ≤ 2)) he.le).trans_eq (by ring)

end

end NearTransversals.Reveal
