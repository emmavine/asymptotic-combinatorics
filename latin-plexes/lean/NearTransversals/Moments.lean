module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A finite moment functional

All applications have degree at most the order. The exact centered
recursion avoids an auxiliary improper integral and its tail bounds.
-/

namespace NearTransversals.Moments

open Polynomial Finset

noncomputable section

def weight (n k : ℕ) : ℂ := (n : ℂ)^k / n.descFactorial k

def average (n : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum fun i => weight n i • LinearMap.id

def centered (n k : ℕ) : ℂ := average n ((X - 1)^k)

variable {n i : ℕ}

theorem weight_step (hi : i < n) :
    ((n:ℂ)-i) * weight n (i+1) = n * weight n i := by
  have hn : (n:ℂ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi.ne')
  rw [weight, weight, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hi.le, pow_succ]
  field_simp

theorem average_monomial (n k : ℕ) (a : ℂ) :
    average n (C a * X^k) = weight n k * a := by
  rw [C_mul_X_pow_eq_monomial, average, lsum_apply, sum_monomial_index _ _ (by simp)]
  rfl

theorem average_pow (n k : ℕ) : average n (X^k) = weight n k := by
  simpa using average_monomial n k 1

@[simp] theorem average_one (n : ℕ) : average n 1 = 1 := by
  simpa [weight] using average_pow n 0

theorem average_scalar (n : ℕ) (a : ℂ) (P : ℂ[X]) :
    average n (C a * P) = a * average n P := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem differential_monomial (hi : i < n) (a : ℂ) :
    (n:ℂ) * average n ((X-1)*(C a*X^i)) =
      average n (X^2 * derivative (C a*X^i)) := by
  have he : (X:ℂ[X])^2 * derivative (C a*X^i) = C (a*i) * X^(i+1) := by
    cases i with
    | zero => simp
    | succ i =>
      rw [derivative_C_mul_X_pow, Nat.add_one_sub_one]
      ring
  rw [he, sub_mul, one_mul, show X * (C a * X^i) = C a * X^(i+1) by ring,
    map_sub, average_monomial, average_monomial, average_monomial]
  linear_combination a * weight_step hi

theorem differential (P : ℂ[X]) (hp : P.natDegree < n) :
    (n:ℂ) * average n ((X-1)*P) = average n (X^2 * derivative P) := by
  rw [P.as_sum_range_C_mul_X_pow' hp]
  simp only [map_sum, mul_sum]
  exact sum_congr rfl fun i hi => differential_monomial (mem_range.mp hi) _

@[simp] theorem centered_zero (n : ℕ) : centered n 0 = 1 := by simp [centered]

theorem centered_one (hn : 0 < n) : centered n 1 = 0 := by
  have hh := differential (1 : ℂ[X]) (by simpa using hn)
  have he : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa [centered, he] using hh

theorem centered_step (hi : i+2 ≤ n) :
    ((n:ℂ)-(i+1)) * centered n (i+2) =
      (i+1:ℂ) * (centered n i + 2 * centered n (i+1)) := by
  let V : ℂ[X] := X-1
  have hd : V.natDegree = 1 := by simpa [V] using natDegree_X_sub_C (1:ℂ)
  have he : X^2 * derivative (V^(i+1)) =
      C (i+1:ℂ) * (V^i + (V^(i+1) + V^(i+1)) + V^(i+2)) := by
    have hu : derivative V = 1 := by simp [V]
    rw [derivative_pow_succ, hu, mul_one, show X = V+1 by unfold V; ring]
    ring
  have hh := differential (n := n) (V^(i+1))
    (natDegree_pow_le.trans_lt (by rw [hd, mul_one]; omega))
  rw [he, average_scalar, map_add, map_add, map_add, show (X-1)*V^(i+1) = V^(i+2)
    by exact (pow_succ' V (i+1)).symm] at hh
  change ((n:ℂ)-(i+1))*average n (V^(i+2)) =
    (i+1:ℂ) * (average n (V^i) + 2 * average n (V^(i+1)))
  linear_combination hh

end

end NearTransversals.Moments
