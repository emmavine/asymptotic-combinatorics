module

public import ProperPlex.Phases.Base
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distance to the nearest integer and energy inequalities -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Finset

variable {I V E : Type}

theorem turnDist_nonneg (x : ℝ) : 0 ≤ turnDist x := abs_nonneg _

theorem turnDist_le_half (x : ℝ) : turnDist x ≤ 1 / 2 := abs_sub_round x

theorem turnDist_le_sub (x : ℝ) (k : ℤ) : turnDist x ≤ |x - k| := round_le x k

theorem turnDist_le_abs (x : ℝ) : turnDist x ≤ |x| := by
  simpa using turnDist_le_sub x 0

theorem turnDist_eq_abs {x : ℝ} (hx : |x| ≤ 1 / 2) : turnDist x = |x| := by
  rcases eq_or_ne x (1 / 2) with rfl | he
  · norm_num [turnDist]
  have hx' := abs_le.mp hx
  have hr : round x = 0 := round_eq_zero_iff.mpr ⟨hx'.1, lt_of_le_of_ne hx'.2 he⟩
  simp [turnDist, hr]

@[simp] theorem turnDist_zero : turnDist 0 = 0 := by simp [turnDist]

@[simp] theorem turnDist_int (k : ℤ) : turnDist k = 0 := by simp [turnDist]

theorem Turns.turnDist_eq {x y : ℝ} (h : Turns x y) : turnDist x = turnDist y := by
  obtain ⟨k, rfl⟩ := h
  unfold turnDist
  rw [round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]

@[simp] theorem turnDist_add_int (x : ℝ) (k : ℤ) : turnDist (x + k) = turnDist x :=
  Turns.turnDist_eq ⟨k, rfl⟩

@[simp] theorem turnDist_sub_int (x : ℝ) (k : ℤ) : turnDist (x - k) = turnDist x :=
  Turns.turnDist_eq ⟨-k, by rw [Int.cast_neg, sub_eq_add_neg]⟩

theorem turnDist_add_le (x y : ℝ) : turnDist (x + y) ≤ turnDist x + turnDist y := by
  refine (turnDist_le_sub _ (round x + round y)).trans ?_
  rw [Int.cast_add, show x + y - (round x + round y : ℝ) =
    (x - round x) + (y - round y) by ring]
  exact abs_add_le _ _

@[simp] theorem turnDist_neg (x : ℝ) : turnDist (-x) = turnDist x := by
  have h (u : ℝ) : turnDist (-u) ≤ turnDist u := by
    refine (turnDist_le_sub _ (-round u)).trans_eq ?_
    rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]
    rfl
  exact le_antisymm (h x) (by simpa only [neg_neg] using h (-x))

theorem turnDist_sub_le (x y : ℝ) : turnDist (x - y) ≤ turnDist x + turnDist y := by
  simpa only [turnDist_neg, sub_eq_add_neg] using turnDist_add_le x (-y)

theorem turnDist_sub_comm (x y : ℝ) : turnDist (x - y) = turnDist (y - x) := by
  rw [← turnDist_neg, neg_sub]

theorem turnDist_sum_le (s : Finset I) (f : I → ℝ) :
    turnDist (∑ i ∈ s, f i) ≤ ∑ i ∈ s, turnDist (f i) := by
  refine (turnDist_le_sub _ (∑ i ∈ s, round (f i))).trans ?_
  rw [Int.cast_sum, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem sum_sq_bound (s : Finset I) (f : I → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

theorem turnDist_sum_sq_le (s : Finset I) (f : I → ℝ) :
    turnDist (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, turnDist (f i) ^ 2 :=
  (pow_le_pow_left₀ (turnDist_nonneg _) (turnDist_sum_le s f) 2).trans
    (sum_sq_bound s fun i => turnDist (f i))

theorem turnDist_sub_sq_le (x y : ℝ) :
    turnDist (x - y) ^ 2 ≤ 2 * (turnDist x ^ 2 + turnDist y ^ 2) := by
  refine (pow_le_pow_left₀ (turnDist_nonneg _) (turnDist_sub_le x y) 2).trans ?_
  nlinarith only [sq_nonneg (turnDist x - turnDist y)]

variable [Fintype E] (A : E → Finset V)

theorem energy_nonneg (θ : V → ℝ) : 0 ≤ energy A θ :=
  sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem energy_zero : energy A 0 = 0 := by simp [energy, cellSum]

@[simp] theorem energy_neg (θ : V → ℝ) : energy A (-θ) = energy A θ := by
  simp [energy, cellSum, sum_neg_distrib]

theorem energy_sub_le (θ η : V → ℝ) :
    energy A (θ - η) ≤ 2 * (energy A θ + energy A η) := by
  unfold energy
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun e _ => ?_
  simp only [cellSum, Pi.sub_apply, sum_sub_distrib]
  exact turnDist_sub_sq_le _ _

theorem energy_add_le (θ η : V → ℝ) :
    energy A (θ + η) ≤ 2 * (energy A θ + energy A η) := by
  simpa using energy_sub_le A θ (-η)

theorem energy_sum_le (s : Finset I) (θ : I → V → ℝ) :
    energy A (∑ i ∈ s, θ i) ≤ s.card * ∑ i ∈ s, energy A (θ i) := by
  unfold energy
  rw [sum_comm (s := s), mul_sum]
  refine sum_le_sum fun e _ => ?_
  simp only [cellSum, Finset.sum_apply]
  rw [sum_comm]
  exact turnDist_sum_sq_le _ _

end ProperPlex

end
