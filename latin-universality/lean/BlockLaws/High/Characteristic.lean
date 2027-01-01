module

public import BlockLaws.Exposure.Average
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Finite characteristic functions and a single separating pair

One ordered pair of atoms suffices for the contraction. The proof uses
a product identity for independent finite samples.
-/

namespace BlockLaws.High

open Finset Exposure Real

noncomputable section

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {q : β → ℝ}

def wave (q g : β → ℝ) : ℂ := ∑ b, (q b : ℂ) * Complex.exp (g b * Complex.I)

theorem wave_re (q g : β → ℝ) : (wave q g).re = avg q (fun b => cos (g b)) := by
  simp [wave,avg,Complex.re_sum,Complex.exp_ofReal_mul_I_re]

theorem wave_im (q g : β → ℝ) : (wave q g).im = avg q (fun b => sin (g b)) := by
  simp [wave,avg,Complex.im_sum,Complex.exp_ofReal_mul_I_im]

theorem wave_square (q g : β → ℝ) :
    ‖wave q g‖ ^ 2 = avg q (fun a => avg q (fun b => cos (g a - g b))) := by
  have he := Complex.sq_norm_sub_sq_re (wave q g)
  rw [wave_re,wave_im] at he
  simp only [cos_sub,avg_add,mul_avg,avg_mul]
  linarith

theorem wave_loss (hq : IsLaw q) (g : β → ℝ) :
    1 - ‖wave q g‖ ^ 2 = avg q (fun a => avg q (fun b => 1 - cos (g a - g b))) := by
  simp only [wave_square,avg_sub,avg_const hq]

theorem atom_lower (hq : IsLaw q) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) (b : β) :
    q b * f b ≤ avg q f :=
  single_le_sum (f := fun b => q b * f b)
    (fun b _ => mul_nonneg (hq.1 b) (hf b)) (mem_univ b)

theorem avg_nn (hq : IsLaw q) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) : 0 ≤ avg q f :=
  sum_nonneg fun b _ => mul_nonneg (hq.1 b) (hf b)

theorem wave_pair (hq : IsLaw q) (g : β → ℝ) (a b : β) :
    q a * q b * (1 - cos (g a - g b)) ≤ 1 - ‖wave q g‖ ^ 2 := by
  rw [wave_loss hq, mul_assoc]
  have hn (a b : β) : 0 ≤ 1 - cos (g a - g b) := sub_nonneg.mpr (cos_le_one _)
  exact (mul_le_mul_of_nonneg_left (atom_lower hq (hn a) b) (hq.1 a)).trans
    (atom_lower hq (fun a => avg_nn hq (hn a)) a)

theorem wave_bound (hq : IsLaw q) (g : β → ℝ) (a b : β) {r : ℝ}
    (hr : 2 * r ≤ q a * q b * (1 - cos (g a - g b))) :
    ‖wave q g‖ ≤ exp (-r) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq (exp _), ← exp_add]
  linarith [hr.trans (wave_pair hq g a b), add_one_le_exp (-r + -r)]

theorem wave_product (q : β → ℝ) (g : α → β → ℝ) :
    wave (iid q) (fun Y => ∑ y, g y (Y y)) = ∏ y, wave q (g y) := by
  unfold wave iid
  rw [Fintype.prod_sum (κ := fun _ : α => β)]
  apply sum_congr rfl
  intro Y _
  rw [Complex.ofReal_prod,Complex.ofReal_sum,sum_mul,Complex.exp_sum,prod_mul_distrib]

/-- Column estimates turn into a lower bound for the mean loss. -/
theorem wave_mean (hq : IsLaw q) (g : α → β → ℝ) (r : α → ℝ)
    (hr : ∀ y, ‖wave q (g y)‖ ≤ exp (-r y)) :
    1 - exp (-(∑ y, r y)) ≤ avg (iid q) (fun Y => 1 - cos (∑ y, g y (Y y))) := by
  rw [avg_sub,avg_const (iid_law α hq),sub_le_sub_iff_left,
    ← wave_re, wave_product, ← sum_neg_distrib, exp_sum]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun y _ => hr y)

theorem linear_loss {x K : ℝ} (hx : 0 ≤ x) (hK : x ≤ K) :
    x / (1 + K) ≤ 1 - exp (-x) := by
  have hp : 0 < 1+x := by positivity
  have he : exp (-x) ≤ 1 / (1+x) := by
    rw [le_div_iff₀ hp]
    calc
      _ ≤ exp (-x) * exp x := by
        exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp x]) (exp_pos _).le
      _ = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  have he' : x/(1+x) + 1/(1+x) = 1 := by rw [← add_div,add_comm x,div_self hp.ne']
  exact (div_le_div_of_nonneg_left hx hp (by linarith : 1 + x ≤ 1 + K)).trans
    (by linarith)

end
end BlockLaws.High
