module

public import ArcMarginals.Realization.Statement
public import ArcMarginals.BetheBound

@[expose] public section

/-!
# `per W ≥ e^{-m}` for doubly stochastic `W`

The weak form of van der Waerden's bound, deduced from the Bethe lower bound for the permanent.
-/

namespace Realization

open Finset Real

variable {V : Type} [Fintype V] [DecidableEq V]

theorem exp_neg_card_le_permanent {W : V → V → ℝ} (hW : Bistochastic W) :
    exp (-(Fintype.card V : ℝ)) ≤ Matrix.permanent (Matrix.of W) := by
  have hle : ∀ i j, W i j ≤ 1 := fun i j =>
    (single_le_sum (fun k _ => hW.nonneg i k) (mem_univ j)).trans_eq (hW.row i)
  have hA : BeyondBethe.BetheAdmissible (Matrix.of W) (Matrix.of W) := by
    refine ⟨⟨fun i j => hW.nonneg i j, fun i => hW.row i, fun j => hW.col j⟩, fun _ _ h => h⟩
  refine le_trans (exp_le_exp.2 ?_) (BetheBound.admissible (fun i j => hW.nonneg i j) hA)
  unfold BeyondBethe.betheObjective BeyondBethe.betheRowObjective
  have h : ∀ i j, -W i j ≤ W i j * log (W i j) + negMulLog (W i j) + (1 - W i j) * log (1 - W i j) := by
    intro i j
    have e : W i j * log (W i j) + negMulLog (W i j) = 0 := by rw [negMulLog]; ring
    rw [e, zero_add]
    have h1 : 0 ≤ 1 - W i j := by have := hle i j; linarith
    have := Real.self_sub_one_le_mul_log h1
    linarith
  have h2 := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [sum_neg_distrib, hW.row, sum_const, card_univ, nsmul_eq_mul, mul_one] at h2
  simpa using h2

end Realization
