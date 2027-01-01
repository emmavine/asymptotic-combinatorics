module

public import BlockLaws.Exact.Axis

/-!
# Contraction on a single axis

Only the second vector needs to have sum zero. This one-sided formulation
avoids expanding a product of two centered arrays.
-/

@[expose] public section

namespace BlockLaws.Exact
open Finset Exposure
noncomputable section

variable {n i : ℕ} {s : Sizes i}

/-- Contract a vector with the deviation of one color across the positions. -/
def project (s : Sizes i) (a : Fin i) (X : Paint n i) (f : Fin n → ℝ) : ℝ :=
  ∑ x, f x * dev (prob n s) (X x) a

/-- On the fixed profile, subtracting a constant has no effect. -/
theorem project_shift (hn : 0 < n) {X : Paint n i} (hx : Fits s X) (a : Fin i)
    (f : Fin n → ℝ) (c : ℝ) :
    project s a X (fun x => f x - c) = project s a X f := by
  simp only [project, sub_mul, sum_sub_distrib]
  rw [← Finset.mul_sum, Model.dev_sum hn hx, mul_zero, sub_zero]

/-- A zero line sum in another direction is preserved under contraction. -/
theorem project_sum_zero {β : Type} [Fintype β] (s : Sizes i) (a : Fin i)
    (X : Paint n i) (f : β → Fin n → ℝ) (hf : ∀ x, ∑ y, f y x = 0) :
    (∑ y, project s a X (f y)) = 0 := by
  unfold project
  rw [sum_comm]
  simp_rw [← Finset.sum_mul, hf, zero_mul, sum_const_zero]

theorem project_mean (hn : 0 < n) (hs : (∑ a, s a) = n)
    (a : Fin i) (f : Fin n → ℝ) :
    avg (uniform n s) (fun X => project s a X f) = 0 := by
  unfold project
  rw [avg_sum]
  refine sum_eq_zero fun x _ => ?_
  rw [mul_avg, one_site hn hs x (fun c => dev (prob n s) c a),
    avg_dev (prob_law hn hs), mul_zero]

/-- Apply the covariance in position space to a vector orthogonal to constants. -/
theorem pair_action (hn : 1 < n) (hs : (∑ a, s a) = n) (a b : Fin i)
    (g : Fin n → ℝ) (hg : ∑ y, g y = 0) (x : Fin n) :
    (∑ y, g y * pairMoment s a b x y) = g x * correction n s a b := by
  simp_rw [pair_formula hn hs, mul_sub, sum_sub_distrib]
  rw [← Finset.sum_mul, hg, zero_mul, sub_zero]
  simp only [mul_ite, mul_zero, sum_ite_eq, if_pos (mem_univ _)]

/-- Finite population contraction, with a centered second vector. -/
theorem project_product (hn : 1 < n) (hs : (∑ a, s a) = n) (a b : Fin i)
    (f g : Fin n → ℝ) (hg : ∑ y, g y = 0) :
    avg (uniform n s) (fun X => project s a X f * project s b X g) =
      correction n s a b * ∑ x, f x * g x := by
  calc
    _ = ∑ x, f x * ∑ y, g y * pairMoment s a b x y := by
      simp only [project, Finset.sum_mul]
      simp only [Finset.mul_sum, avg_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [pairMoment, ← mul_avg, ← mul_avg]
      congr 1
      funext X
      ring
    _ = _ := by
      simp_rw [pair_action hn hs a b g hg]
      rw [Finset.mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      ring

end
end BlockLaws.Exact
