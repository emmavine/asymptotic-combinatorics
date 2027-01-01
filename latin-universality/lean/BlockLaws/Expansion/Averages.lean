module

public import BlockLaws.Expansion.Statement

/-!
# Real and complex finite averages
-/

@[expose] public section

namespace BlockLaws.Expansion
open Finset
noncomputable section

variable {α : Type} [Fintype α] {r : α → ℝ}

theorem cavg_add (r : α → ℝ) (f g : α → ℂ) :
    cavg r (fun a => f a + g a) = cavg r f + cavg r g := by
  simp only [cavg, mul_add, sum_add_distrib]

theorem cavg_sub (r : α → ℝ) (f g : α → ℂ) :
    cavg r (fun a => f a - g a) = cavg r f - cavg r g := by
  simp only [cavg, mul_sub, sum_sub_distrib]

theorem cavg_mul_right (r : α → ℝ) (f : α → ℂ) (z : ℂ) :
    cavg r (fun a => f a * z) = cavg r f * z := by
  simp only [cavg, Finset.sum_mul, mul_assoc]

theorem cavg_div (r : α → ℝ) (f : α → ℂ) (z : ℂ) :
    cavg r (fun a => f a / z) = cavg r f / z := by
  simp only [div_eq_mul_inv, cavg_mul_right]

theorem cavg_real (r f : α → ℝ) :
    cavg r (fun a => (f a : ℂ)) = (avg r f : ℂ) := by
  simp only [cavg, avg, Complex.ofReal_sum, Complex.ofReal_mul]

theorem cavg_one (hr : IsLaw r) : cavg r (fun _ => 1) = 1 := by
  simp only [cavg, mul_one, ← Complex.ofReal_sum, hr.2, Complex.ofReal_one]

theorem norm_cavg_le (hr : IsLaw r) (g : α → ℂ) :
    ‖cavg r g‖ ≤ avg r (fun a => ‖g a‖) := by
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun a _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr.1 a)]

theorem avg_mono (hr : IsLaw r) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    avg r f ≤ avg r g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hr.1 a)

theorem avg_const (hr : IsLaw r) (b : ℝ) : avg r (fun _ => b) = b := by
  rw [avg, ← Finset.sum_mul, hr.2, one_mul]

theorem avg_mul (r f : α → ℝ) (b : ℝ) : avg r (fun a => b * f a) = b * avg r f := by
  rw [avg, avg, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem moment_nonneg (hr : IsLaw r) (g : α → ℂ) : 0 ≤ moment r g :=
  sum_nonneg fun a _ => mul_nonneg (hr.1 a) (sq_nonneg _)

/-- The complex quadratic coefficient may involve cancellation. -/
theorem norm_quadratic_le (hr : IsLaw r) (g : α → ℂ) :
    ‖quadratic r g‖ ≤ moment r g / 2 := by
  rw [quadratic, norm_div, Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold moment
  apply (norm_cavg_le hr (fun a => g a ^ 2)).trans
  exact avg_mono hr fun a => (Complex.norm_pow (g a) 2).le

theorem moment_le (hr : IsLaw r) {g : α → ℂ} {e : ℝ}
    (hu : 2 * e ≤ 1) (hg : ∀ a, ‖g a‖ ≤ 2 * e) : moment r g ≤ 2 * e := by
  refine le_trans ?_ (avg_const hr (2 * e)).le
  apply avg_mono hr
  intro a
  rw [sq]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((hg a).trans hu)).trans (hg a)

end
end BlockLaws.Expansion
