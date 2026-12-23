module

public import Mathlib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The threshold between the cases (b) and (c)

`freeExp = 1/1000`. A direction with fewer than `2^{freeExp · n}` free edges is treated directly (`NearlyFull/`). Everywhere
else the only property used is that `2^{freeExp · n}` is larger than every fixed power of `n` for `n` large.

This is the only place where the value of the constant appears in a definition. `NearlyFull/NumericalConditions.lean` uses
the value; the other files use only `freeExp_pos` and `freeExp_le_half`.
-/

namespace Combined

/-- Exponent of the threshold between the cases (b) and (c). -/
noncomputable def freeExp : ℝ := 1 / 1000

lemma freeExp_pos : 0 < freeExp := by unfold freeExp; norm_num

lemma freeExp_le_half : freeExp ≤ 1 / 2 := by unfold freeExp; norm_num

/-- The rate of the threshold, written with the exponential function. -/
lemma log_free_pos : 0 < Real.log 2 * freeExp := mul_pos (Real.log_pos one_lt_two) freeExp_pos

lemma freeExp_mul_nonneg (n : ℕ) : 0 ≤ freeExp * (n : ℝ) := mul_nonneg freeExp_pos.le (Nat.cast_nonneg n)

lemma freeExp_mul_le_half (n : ℕ) : freeExp * (n : ℝ) ≤ (n : ℝ) / 2 := by
  have := mul_le_mul_of_nonneg_right freeExp_le_half (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- The threshold is at most `2^{n/2}`. -/
lemma two_free_le_half (n : ℕ) : (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (freeExp_mul_le_half n)

/-- The threshold is at most `2^n`. -/
lemma two_free_le_pow (n : ℕ) : (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ (2 : ℝ) ^ n := by
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ((freeExp_mul_le_half n).trans ?_)
  linarith [Nat.cast_nonneg (α := ℝ) n]

end Combined
