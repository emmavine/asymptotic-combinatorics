module

public import LargeDegrees.Statement

@[expose] public section

/-!
# The hypotheses of the statements can be satisfied

`ω ≡ 3` is a `SlowFunction`, and the complete graph has `SpecBound (⊤) r` for every `r ≥ 1`.
-/

namespace LargeDegrees

open Finset BoundedDegree Spectral

lemma slowFunction_three : SlowFunction fun _ => 3 where
  one_le _ := by norm_num
  isLittleO := (Real.isLittleO_const_log_atTop (c := 3)).comp_tendsto tendsto_natCast_atTop_atTop

open scoped Classical in
lemma specBound_top (N : ℕ) {r : ℝ} (hr : 1 ≤ r) : SpecBound (⊤ : SimpleGraph (Fin N)) r := by
  intro x hx
  have hs : (0 : ℝ) ≤ ∑ v, x v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h : quad (⊤ : SimpleGraph (Fin N)) x = -∑ v, x v ^ 2 := by
    have e : ∀ u v : Fin N, (if u = v then (0 : ℝ) else x u * x v)
        = x u * x v - (if u = v then x u * x v else 0) := by
      intro u v
      split_ifs <;> ring
    unfold quad
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, ne_eq, ite_not, ite_mul, one_mul, zero_mul]
    simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
    rw [← sum_mul_sum, hx, mul_zero, zero_sub]
    exact congrArg Neg.neg (sum_congr rfl fun v _ => (sq (x v)).symm)
  rw [h, abs_neg, abs_of_nonneg hs]
  exact le_mul_of_one_le_left hs hr

end LargeDegrees
