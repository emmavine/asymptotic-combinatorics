module

public import PermutationDecompositions.Skeleton

@[expose] public section

/-! The logarithmic scale in terms of the rank and the degree. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Decomp Filter

namespace Scale

/-- Bounds convenient for both families. -/
structure Growth (P r N D : ℕ) (L : ℝ) : Prop where
  lower : 2^r ≤ 4*N
  upper : N ≤ (r^P)^r
  cover : r ≤ P*D
  degree : D ≤ r^P
  energy : L ≤ (r : ℝ)^(4*P+4)

variable {P r N D : ℕ} {L : ℝ}

theorem size (h : Growth P r N D L) : r ≤ 4*N := r.lt_two_pow_self.le.trans h.lower

theorem lower_scale (hr : 16 ≤ r) (h : Growth P r N D L) (hn : 0 < N) :
    r ≤ 4 * ⌈Real.log (2 * (N : ℝ))⌉₊ := by
  have he : (2 : ℝ)^r ≤ 2 * (2 * (N : ℝ)) := by
    rw [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
    exact_mod_cast h.lower
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at hl
  have hr' : (16 : ℝ) ≤ r := by exact_mod_cast hr
  have hh := Nat.le_ceil (Real.log (2 * (N:ℝ)))
  have ht := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hb : (r:ℝ) ≤ 4 * (⌈Real.log (2 * (N:ℝ))⌉₊ : ℝ) := by
    nlinarith
  exact_mod_cast hb

theorem upper_scale (hr : 16 ≤ r) (hp : P^2 ≤ r)
    (h : Growth P r N D L) (hn : 0 < N) : ⌈Real.log (2 * (N : ℝ))⌉₊ ≤ r^4 := by
  have hr' : (16:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : 0 < (r:ℝ) := by linarith
  have hpr : (P:ℝ) ≤ r := by exact_mod_cast (show P ≤ r by nlinarith)
  have he : (N:ℝ) ≤ ((r:ℝ)^P)^r := by exact_mod_cast h.upper
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_pow] at hl
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.log_le_self hr0.le) (Nat.cast_nonneg P)) hr0.le
  have hc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpr hr0.le) hr0.le
  apply Nat.ceil_le.mpr
  rw [Real.log_mul (by norm_num) (by positivity),Nat.cast_pow]
  have h3 : 1 ≤ (r:ℝ)^3 := one_le_pow₀ (by linarith)
  nlinarith [Real.log_two_lt_d9, mul_nonneg (show 0 ≤ (r:ℝ) - 2 by linarith)
    (show 0 ≤ (r:ℝ)^3 by positivity)]

theorem scales (hr : 16 ≤ r) (hp : P^2 ≤ r)
    (h : Growth P r N D L) (hn : 0 < N) :
    let w := ⌈Real.log (2 * (N : ℝ))⌉₊
    r ≤ w^2 ∧ w ≤ D^8 := by
  intro w
  have hl : r ≤ 4 * w := lower_scale hr h hn
  have hd : P ≤ D := by nlinarith [h.cover]
  have hrd : r ≤ D^2 := by nlinarith [h.cover]
  refine ⟨by nlinarith, (upper_scale hr hp h hn).trans ?_⟩
  rw [show 8 = 2*4 by decide, pow_mul]
  exact Nat.pow_le_pow_left hrd 4

end Scale

end

end PermutationDecompositions
