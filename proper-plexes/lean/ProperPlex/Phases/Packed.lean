module

public import ProperPlex.Phases.Gram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A packing bound using the number of possible column classes -/

@[expose] public section

namespace ProperPlex.Phases

open Finset

variable {I X A : Type} [Fintype I] [Fintype X] [Fintype A]

theorem class_count [DecidableEq A] (g : X → A) :
    (Fintype.card X : ℝ) ^ 2 ≤
      (Fintype.card A : ℝ) * ∑ x, (#{y | g y = g x} : ℝ) := by
  let c (a : A) := (#{y | g y = a} : ℝ)
  have he : (∑ a, c a) = Fintype.card X := by
    unfold c
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    simp
  have hh : (∑ a, c a ^ 2) = ∑ x, c (g x) := by
    rw [← sum_fiberwise' univ g c]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_const, nsmul_eq_mul, pow_two]
  have ht := sum_sq_bound univ c
  rw [card_univ, he, hh] at ht
  exact ht

/-- Count only pairs of columns in the same class. The remaining
terms in the transposed sum are nonnegative. -/
theorem corr_lower (U : I → X → ℂ) (hU : ∀ i x, ‖U i x‖ = 1)
    (g : X → A) (hg : ∀ x y, g x = g y → ∀ i, U i x = U i y) :
    (Fintype.card X : ℝ) ^ 2 * Fintype.card I ^ 2 ≤
      (Fintype.card A : ℝ) * (∑ i, ∑ j, ‖corr U i j‖ ^ 2) := by
  classical
  rw [corr_transpose]
  refine (mul_le_mul_of_nonneg_right (class_count g) (sq_nonneg _)).trans ?_
  rw [mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine sum_le_sum fun x _ => ?_
  calc
    _ = ∑ y ∈ univ.filter (fun y => g y = g x), ‖corr (Function.swap U) x y‖ ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun y hy => ?_
      have he := hg x y (mem_filter.mp hy).2.symm
      rw [corr_eq_card (Function.swap U) (fun u i => hU i u) he, Complex.norm_natCast]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem packing_numeric {M N D T : ℝ} (hm : 0 < M) (hn : 0 ≤ N) (hd : 0 ≤ D)
    (ht : 2 * D * T ≤ M ^ 2) (h : M ^ 2 * N ^ 2 ≤ D * (N * (M ^ 2 + N * T))) :
    N ≤ 2 * D := by
  by_contra! hbad
  have hp : 0 < N := lt_of_le_of_lt (by positivity) hbad
  have ha := mul_lt_mul_of_pos_right hbad (show 0 < M ^ 2 * N by positivity)
  have hb := mul_le_mul_of_nonneg_right ht (sq_nonneg N)
  linarith only [h, ha, hb]

/-- A family with small pairwise correlations has at most twice as many
members as the number of possible column classes. -/
theorem packing (U : I → X → ℂ) (hU : ∀ i x, ‖U i x‖ = 1)
    (g : X → A) (hg : ∀ x y, g x = g y → ∀ i, U i x = U i y)
    (hX : 0 < Fintype.card X) {T : ℝ} (hT : 0 ≤ T)
    (hoff : ∀ i j, i ≠ j → ‖corr U i j‖ ^ 2 ≤ T)
    (ht : 2 * (Fintype.card A : ℝ) * T ≤ (Fintype.card X : ℝ) ^ 2) :
    Fintype.card I ≤ 2 * Fintype.card A := by
  have h := (corr_lower U hU g hg).trans
    (mul_le_mul_of_nonneg_left (corr_upper U hU hT hoff) (Nat.cast_nonneg _))
  have he := packing_numeric (by exact_mod_cast hX) (Nat.cast_nonneg _) (Nat.cast_nonneg _) ht h
  exact_mod_cast he

end ProperPlex.Phases
