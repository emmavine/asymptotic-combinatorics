module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

/-! A finite coefficient filter for the projections and the marker. -/

namespace NearTransversals

open Finset

noncomputable section

variable {N : ℕ} {ω : ℂ}

theorem root_orthogonal (h : IsPrimitiveRoot ω N) {i j : ℕ} (hi : i < N) (hj : j < N) :
    ∑ t ∈ range N, (ω^t)^i / (ω^t)^j = if i = j then (N:ℂ) else 0 := by
  have hn := Nat.ne_of_gt (Nat.zero_lt_of_lt hi)
  have hw := h.ne_zero hn
  have he (t : ℕ) : (ω^t)^i / (ω^t)^j = (ω^i / ω^j)^t := by
    rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm t i, mul_comm t j]
  simp only [he]
  split
  · rename_i hij
    rw [hij, div_self (pow_ne_zero _ hw)]
    simp
  · rename_i hij
    have hh : ω^i / ω^j ≠ 1 := fun e => hij
      (h.pow_inj hi hj ((div_eq_one_iff_eq (pow_ne_zero _ hw)).mp e))
    rw [geom_sum_eq hh, div_pow, ← pow_mul, ← pow_mul, mul_comm i N, mul_comm j N,
      pow_mul, pow_mul, h.pow_eq_one]
    simp

theorem root_filter {ι : Type*} (s : Finset ι) (d : ι → ℕ) (a : ι → ℂ)
    (h : IsPrimitiveRoot ω N) (hd : ∀ i ∈ s, d i < N) {j : ℕ} (hj : j < N) :
    ∑ t ∈ range N, (∑ i ∈ s, (ω^t)^(d i) * a i) / (ω^t)^j =
      N * ∑ i ∈ s with d i = j, a i := by
  simp only [div_eq_mul_inv, sum_mul]
  simp only [← div_eq_mul_inv]
  rw [sum_comm, sum_filter, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mul_div_right_comm _ (a i), ← sum_mul, root_orthogonal h (hd i hi) hj]
  split <;> simp

theorem coefficient_bound {ι : Type*} (s : Finset ι) (d : ι → ℕ) (a : ι → ℂ)
    (hd : ∀ i ∈ s, d i < N) {j : ℕ} (hj : j < N) {M : ℝ}
    (hu : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ i ∈ s, z^(d i) * a i‖ ≤ M) :
    ‖∑ i ∈ s with d i = j, a i‖ ≤ M := by
  have hn := Nat.ne_of_gt (Nat.zero_lt_of_lt hj)
  let ω := Complex.exp (2 * Real.pi * Complex.I / N)
  have h : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hn
  have hw (t : ℕ) : ‖ω^t‖ = 1 := by rw [norm_pow, h.norm'_eq_one hn, one_pow]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
  rw [← Complex.norm_natCast N, ← norm_mul, ← root_filter s d a h hd hj]
  refine (norm_sum_le _ _).trans ?_
  rw [Complex.norm_natCast, ← show ∑ _ ∈ range N, M = (N:ℝ)*M by simp]
  apply sum_le_sum
  intro t _
  rw [norm_div, norm_pow (ω^t), hw, one_pow, div_one]
  exact hu _ (hw t)

end

end NearTransversals
