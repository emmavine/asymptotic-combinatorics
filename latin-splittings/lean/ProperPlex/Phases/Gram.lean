module

public import ProperPlex.Phases.Wave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Squared row correlations and squared column correlations -/

@[expose] public section

noncomputable section

namespace ProperPlex.Phases

open Finset SteinerArithmetic
open scoped ComplexConjugate

variable {I X : Type} [Fintype I] [Fintype X]

/-- Row correlations without normalization. -/
def corr (U : I → X → ℂ) (i j : I) := ∑ x, U i x * conj (U j x)

theorem corr_eq_card (U : I → X → ℂ) (hU : ∀ i x, ‖U i x‖ = 1)
    {i j : I} (he : ∀ x, U i x = U j x) :
    corr U i j = (Fintype.card X : ℂ) := by
  unfold corr
  simp_rw [he, mul_conj_unit (hU j _)]
  simp

theorem corr_sq (U : I → X → ℂ) (i j : I) :
    ((‖corr U i j‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ y, (U i x * conj (U j x)) * (conj (U i y) * U j y) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', corr, map_sum, sum_mul]
  simp only [map_mul, starRingEnd_self_apply, mul_sum]

theorem four_sums (f : I → I → X → X → ℂ) :
    (∑ i, ∑ j, ∑ x, ∑ y, f i j x y) = ∑ x, ∑ y, ∑ i, ∑ j, f i j x y := by
  calc
    _ = ∑ i, ∑ x, ∑ j, ∑ y, f i j x y := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x, ∑ i, ∑ j, ∑ y, f i j x y := sum_comm
    _ = ∑ x, ∑ i, ∑ y, ∑ j, f i j x y :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- Swapping the two pairs of indices in the sum of squared correlations. -/
theorem corr_transpose (U : I → X → ℂ) :
    (∑ i, ∑ j, ‖corr U i j‖ ^ 2) = ∑ x, ∑ y, ‖corr (Function.swap U) x y‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, corr_sq]
  rw [four_sums]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold Function.swap
  ring

theorem corr_upper (U : I → X → ℂ) (hU : ∀ i x, ‖U i x‖ = 1)
    {T : ℝ} (hT : 0 ≤ T) (hoff : ∀ i j, i ≠ j → ‖corr U i j‖ ^ 2 ≤ T) :
    (∑ i, ∑ j, ‖corr U i j‖ ^ 2) ≤ (Fintype.card I : ℝ) *
      ((Fintype.card X : ℝ) ^ 2 + Fintype.card I * T) := by
  classical
  calc
    _ ≤ ∑ i, ∑ j : I, ((if j = i then (Fintype.card X : ℝ) ^ 2 else 0) + T) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h : j = i
      · subst j
        rw [if_pos rfl, corr_eq_card U hU (fun _ => rfl), Complex.norm_natCast]
        exact le_add_of_nonneg_right hT
      · rw [if_neg h, zero_add]
        exact hoff _ _ (Ne.symm h)
    _ = _ := by simp [sum_add_distrib, nsmul_eq_mul, mul_add]

end ProperPlex.Phases

end
