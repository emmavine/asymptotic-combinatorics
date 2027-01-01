module

public import BlockLaws.Expansion.Averages
public import BlockLaws.Expansion.Skeleton

/-!
# Relative error of one centered factor

The cubic Taylor remainder is bounded by the maximum projection times
the second moment. The same second moment controls the cost of removing
the complex quadratic term.
-/

@[expose] public section

namespace BlockLaws.Expansion
open Finset
noncomputable section

/-- A cubic remainder estimate in the form needed for averaging. -/
theorem cubic_remainder {v : ℂ} {e : ℝ} (hu : 2 * e ≤ 1) (hv : ‖v‖ ≤ 2 * e) :
    ‖Complex.exp v - (1 + v + v ^ 2 / 2)‖ ≤ 6 * e * ‖v‖ ^ 2 := by
  have ht := Complex.norm_exp_sub_sum_le_norm_mul_exp v 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  apply ht.trans
  calc
    _ ≤ ‖v‖ ^ 3 * 3 := mul_le_mul_of_nonneg_left
      (exp_le_three (norm_nonneg _) (hv.trans hu)) (by positivity)
    _ = 3 * ‖v‖ * ‖v‖ ^ 2 := by ring
    _ ≤ 3 * (2 * e) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by norm_num)) (sq_nonneg _)
    _ = _ := by ring

variable {α : Type} [Fintype α] {r : α → ℝ} {g : α → ℂ} {e : ℝ}

/-- The linear term disappears after averaging. -/
theorem centered_remainder (hr : IsLaw r) (hc : cavg r g = 0)
    (hu : 2 * e ≤ 1) (hg : ∀ a, ‖g a‖ ≤ 2 * e) :
    ‖cavg r (fun a => Complex.exp (g a)) - (1 + quadratic r g)‖ ≤
      6 * e * moment r g := by
  have he : cavg r (fun a => Complex.exp (g a) - (1 + g a + g a ^ 2 / 2)) =
      cavg r (fun a => Complex.exp (g a)) - (1 + quadratic r g) := by
    rw [cavg_sub, cavg_add, cavg_add, cavg_div, cavg_one hr, hc, add_zero, quadratic]
  rw [← he, moment, ← avg_mul]
  exact (norm_cavg_le hr _).trans (avg_mono hr fun a => cubic_remainder hu (hg a))

/-- The extra cost of exponentiating the quadratic term is of higher order. -/
theorem quadratic_remainder (hr : IsLaw r) (he : 0 ≤ e)
    (hu : 2 * e ≤ 1) (hg : ∀ a, ‖g a‖ ≤ 2 * e) :
    ‖Complex.exp (quadratic r g) - (1 + quadratic r g)‖ ≤ e * moment r g := by
  have hm := moment_nonneg hr g
  have hq := norm_quadratic_le hr g
  have hle : ‖quadratic r g‖ ≤ e := by linarith [moment_le hr hu hg]
  rw [← sub_sub]
  apply (Complex.norm_exp_sub_one_sub_id_le (hle.trans (by linarith))).trans
  rw [sq]
  exact mul_le_mul hle (by linarith) (norm_nonneg _) he

/-- Each corrected factor pays at most 21 times the product of the scalar
smallness parameter and its own positive second moment. -/
theorem corrected_error (hr : IsLaw r) (hc : cavg r g = 0) (he : 0 ≤ e)
    (hu : 2 * e ≤ 1) (hg : ∀ a, ‖g a‖ ≤ 2 * e) :
    ‖corrected r g - 1‖ ≤ 21 * e * moment r g := by
  let V := cavg r (fun a => Complex.exp (g a))
  let b := quadratic r g
  have hq : ‖b‖ ≤ e := by
    unfold b
    linarith [norm_quadratic_le hr g, moment_le hr hu hg]
  have h3 : ‖Complex.exp (-b)‖ ≤ 3 := by
    apply norm_exp_le_three
    rw [norm_neg]
    linarith
  have h7 : ‖V - Complex.exp b‖ ≤ 7 * e * moment r g := by
    rw [show V - Complex.exp b =
      (V - (1 + b)) - (Complex.exp b - (1 + b)) by ring]
    apply (norm_sub_le _ _).trans
    unfold V b
    linarith [centered_remainder hr hc hu hg, quadratic_remainder hr he hu hg]
  have hid : corrected r g - 1 = Complex.exp (-b) * (V - Complex.exp b) := by
    rw [mul_sub, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rfl
  rw [hid, norm_mul]
  exact (mul_le_mul h3 h7 (norm_nonneg _) (by norm_num)).trans_eq (by ring)

end
end BlockLaws.Expansion
