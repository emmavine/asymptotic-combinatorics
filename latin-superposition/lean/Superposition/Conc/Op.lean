module

public import Superposition.Fourth.Load

/-!
# An operator bound through the trace of the cube
-/

@[expose] public section

namespace Superposition

open Finset

/-- For a real matrix `B`, `T = Bᵀ B` and `ζ = Bᵀ u`: `‖ζ‖⁶ ≤ tr (T³) ‖u‖⁶`. -/
theorem op_cube {X P : Type*} [Fintype X] [Fintype P] (B : X → P → ℝ) (u : X → ℝ) :
    (∑ p, (∑ x, B x p * u x) ^ 2) ^ 3 ≤
      (∑ p, ∑ q, ∑ r, (∑ x, B x p * B x q) * (∑ x, B x q * B x r) * (∑ x, B x r * B x p)) * (∑ x, u x ^ 2) ^ 3 := by
  set T : P → P → ℝ := fun p q => ∑ x, B x p * B x q with hT
  set ζ : P → ℝ := fun p => ∑ x, B x p * u x with hζ
  set f : X → ℝ := fun x => ∑ p, B x p * ζ p with hf
  set g : P → ℝ := fun p => ∑ q, T p q * ζ q with hg
  set k : X → ℝ := fun x => ∑ p, B x p * g p with hk
  have symT : ∀ p q, T p q = T q p := fun p q => sum_congr rfl fun x _ => mul_comm _ _
  set x0 := ∑ x, u x ^ 2 with h0
  set x1 := ∑ p, ζ p ^ 2 with h1
  set x2 := ∑ x, f x ^ 2 with h2
  set x3 := ∑ p, g p ^ 2 with h3
  set x4 := ∑ x, k x ^ 2 with h4
  set τ := ∑ p, ∑ q, ∑ r, T p q * T q r * T r p with hτ
  have gB : ∀ p, g p = ∑ x, B x p * f x := by
    intro p
    simp only [hg, hf, hT, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun q _ => by ring
  -- three applications of Cauchy-Schwarz
  have e1 : x1 = ∑ x, f x * u x := by
    simp only [h1, hf, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sq]
    conv_lhs => rw [hζ]
    simp only [sum_mul]
    exact sum_congr rfl fun x _ => by ring
  have e2 : x2 = ∑ p, ζ p * g p := by
    simp only [h2, gB, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sq]
    conv_lhs => rw [hf]
    simp only [sum_mul]
    exact sum_congr rfl fun p _ => by ring
  have e3 : x3 = ∑ x, f x * k x := by
    simp only [h3, hk, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sq]
    conv_lhs => rw [gB p]
    simp only [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← gB p]; ring
  have c1 : x1 ^ 2 ≤ x2 * x0 := by rw [e1]; exact sum_mul_sq_le_sq_mul_sq univ f u
  have c2 : x2 ^ 2 ≤ x1 * x3 := by rw [e2]; exact sum_mul_sq_le_sq_mul_sq univ ζ g
  have c3 : x3 ^ 2 ≤ x2 * x4 := by rw [e3]; exact sum_mul_sq_le_sq_mul_sq univ f k
  -- the Hilbert-Schmidt norm
  set A : X → P → ℝ := fun x p => ∑ q, B x q * T q p with hA
  have kA : ∀ x, k x = ∑ p, A x p * ζ p := by
    intro x
    simp only [hk, hg, hA, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have hs : ∑ x, ∑ p, A x p ^ 2 = τ := by
    have : ∀ x p, A x p ^ 2 = ∑ q, ∑ r, B x q * B x r * (T q p * T r p) := by
      intro x p
      rw [sq, hA, sum_mul_sum]
      exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by ring
    simp only [this]
    rw [sum_comm, hτ]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_mul, symT p q]
    change T q r * (T q p * T r p) = _
    ring
  have c4 : x4 ≤ τ * x1 := by
    rw [h4, ← hs, sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [kA x]; exact sum_mul_sq_le_sq_mul_sq univ (A x) ζ
  have p0 : 0 ≤ x0 := sum_nonneg fun _ _ => sq_nonneg _
  have p1 : 0 ≤ x1 := sum_nonneg fun _ _ => sq_nonneg _
  have p2 : 0 ≤ x2 := sum_nonneg fun _ _ => sq_nonneg _
  have p3 : 0 ≤ x3 := sum_nonneg fun _ _ => sq_nonneg _
  have pτ : 0 ≤ τ := by rw [← hs]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  change x1 ^ 3 ≤ τ * x0 ^ 3
  -- `x2³ ≤ τ x1³`
  have s2 : x2 ^ 3 ≤ τ * x1 ^ 3 := by
    rcases p2.eq_or_lt with z | z
    · rw [← z]; simp; positivity
    have a : x2 ^ 4 ≤ x1 ^ 2 * (x2 * (τ * x1)) := by
      calc x2 ^ 4 = (x2 ^ 2) ^ 2 := by ring
        _ ≤ (x1 * x3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) c2 2
        _ = x1 ^ 2 * x3 ^ 2 := by ring
        _ ≤ x1 ^ 2 * (x2 * (τ * x1)) :=
            mul_le_mul_of_nonneg_left (c3.trans (mul_le_mul_of_nonneg_left c4 p2)) (sq_nonneg _)
    have : x2 * x2 ^ 3 ≤ x2 * (τ * x1 ^ 3) := by linarith [show x2 * x2 ^ 3 = x2 ^ 4 by ring,
      show x1 ^ 2 * (x2 * (τ * x1)) = x2 * (τ * x1 ^ 3) by ring]
    exact le_of_mul_le_mul_left this z
  rcases p1.eq_or_lt with z | z
  · rw [← z]; simp; positivity
  have a : x1 ^ 6 ≤ τ * x1 ^ 3 * x0 ^ 3 := by
    calc x1 ^ 6 = (x1 ^ 2) ^ 3 := by ring
      _ ≤ (x2 * x0) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) c1 3
      _ = x2 ^ 3 * x0 ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right s2 (by positivity)
  have z3 : 0 < x1 ^ 3 := by positivity
  have : x1 ^ 3 * x1 ^ 3 ≤ x1 ^ 3 * (τ * x0 ^ 3) := by linarith [show x1 ^ 3 * x1 ^ 3 = x1 ^ 6 by ring,
    show τ * x1 ^ 3 * x0 ^ 3 = x1 ^ 3 * (τ * x0 ^ 3) by ring]
  exact le_of_mul_le_mul_left this z3

end Superposition
