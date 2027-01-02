module

public import ProperPlex.Phases.Bounds
public import ProperPlex.SteinerArithmetic.Turns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Chord lengths and distances measured in turns -/

@[expose] public section

noncomputable section

namespace ProperPlex.Phases

open Finset SteinerArithmetic
open scoped ComplexConjugate

theorem turn_neg (x : ℝ) : turn (-x) = conj (turn x) := by
  apply mul_left_cancel₀ (show turn x ≠ 0 from norm_ne_zero_iff.mp (by simp))
  rw [← turn_add, add_neg_cancel, mul_conj_unit (turn_norm _)]
  simp [turn]

theorem turn_sub (x y : ℝ) : turn (x - y) = turn x * conj (turn y) := by
  rw [sub_eq_add_neg, turn_add, turn_neg]

theorem chord (x y : ℝ) : ‖turn x - turn y‖ = ‖turn (x - y) - 1‖ := by
  have he : turn x - turn y = (turn (x - y) - 1) * turn y := by
    rw [sub_mul, ← turn_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, turn_norm, mul_one]

theorem chord_upper (x : ℝ) : ‖turn x - 1‖ ≤ 8 * turnDist x := by
  have he : turn (x - round x) = turn x := by
    rw [turn_sub, turn_int, map_one, mul_one]
  simpa only [he, turnDist] using turn_upper (x - round x)

theorem chord_sandwich (x y : ℝ) :
    4 * turnDist (x - y) ≤ ‖turn x - turn y‖ ∧
    ‖turn x - turn y‖ ≤ 8 * turnDist (x - y) := by
  rw [chord]
  exact ⟨turn_round _, chord_upper _⟩

theorem chord_sq_lower (x y : ℝ) :
    16 * turnDist (x - y) ^ 2 ≤ ‖turn x - turn y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (turnDist_nonneg _))
    (chord_sandwich x y).1 2
  linarith

theorem chord_sq_upper (x y : ℝ) :
    ‖turn x - turn y‖ ^ 2 ≤ 64 * turnDist (x - y) ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (chord_sandwich x y).2 2
  linarith

theorem norm_sum_sq {I : Type} (s : Finset I) (f : I → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖f i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sum_sq_bound s fun i => ‖f i‖)

theorem norm_sub_sq (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖ - ‖y‖)]

end ProperPlex.Phases

end
