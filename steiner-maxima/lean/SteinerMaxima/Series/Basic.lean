module

public import Mathlib

@[expose] public section

/-! The scalar coefficients at fixed rank. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Series

def single (c : ℝ) (j : ℕ) := c^j / (j.factorial:ℝ)

def even (s : ℝ) (j : ℕ) := if j%2 = 0 then single s (j/2) else 0

def coef (c e : ℝ) (j : ℕ) := ∑ i ∈ range (j+1), even (-3*e) i * single c (j-i)

def before (c e : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => coef c e j

theorem single_next (c : ℝ) (j : ℕ) : ((j:ℝ)+1) * single c (j+1) = c * single c j := by
  rw [single, single, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

theorem even_next (s : ℝ) (i : ℕ) :
    ((i:ℝ)+2) * even s (i+2) = 2*s*even s i := by
  unfold even
  rw [show (i+2)%2 = i%2 by omega, show (i+2)/2 = i/2+1 by omega]
  split
  next h =>
    have he : (i:ℝ)+2 = 2*((↑(i/2:ℕ):ℝ)+1) := by
      exact_mod_cast (show i+2 = 2*(i/2+1) by omega)
    rw [he, mul_assoc, single_next, mul_assoc]
  simp

theorem coef_zero (c e : ℝ) : coef c e 0 = 1 := by simp [coef,even,single]

theorem coef_one (c e : ℝ) : coef c e 1 = c := by
  norm_num [coef, sum_range_succ, even, single]

lemma linear (c e : ℝ) (j : ℕ) :
    ∑ i ∈ range (j+1+1), even (-3*e) i * (((j+1-i:ℕ):ℝ) * single c (j+1-i)) =
      c * coef c e j := by
  rw [sum_range_succ]
  simp only [tsub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero, coef, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show j+1-i = j-i+1 by omega, Nat.cast_add, Nat.cast_one, single_next, mul_left_comm]

lemma quadratic (c e : ℝ) (j : ℕ) :
    ∑ i ∈ range (j+1+1), (i:ℝ) * even (-3*e) i * single c (j+1-i) =
      -6*e * before c e j := by
  cases j with
  | zero => norm_num [sum_range_succ, even, before]
  | succ j =>
    rw [sum_range_succ', sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero,zero_add,show even (-3*e) 1 = 0 by simp [even],
      mul_zero,before,coef,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show i+1+1 = i+2 by omega, Nat.cast_add, Nat.cast_ofNat, even_next,
      show j+1+1-(i+2) = j-i by omega]
    ring

theorem recursion (c e : ℝ) (j : ℕ) :
    ((j:ℝ)+1) * coef c e (j+1) = c * coef c e j - 6*e * before c e j := by
  rw [sub_eq_add_neg, ← neg_mul, ← neg_mul, ← quadratic, ← linear]
  unfold coef
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [Nat.cast_sub (show i ≤ j+1 by omega), Nat.cast_add, Nat.cast_one]
  ring

end Series

end

end SteinerMaxima
