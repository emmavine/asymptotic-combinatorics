module

public import Mathlib

/-!
# Proposition 3.1: one step of the recursion

If `1/r = φ + ω ∑ ρ_y` with total mass `φ + ω (|Y| + m) = 1`, and if the factors `ρ_y` are within `1 + D_y` of one, then `r` is
within `1 + 2ωm + (1 + 6ωm) ω ∑ D_y` of one. This is (3.7) of the paper, in linear form.
-/

@[expose] public section

open Finset

namespace GrayFine

variable {ι : Type*} {Y : Finset ι} {ρ D : ι → ℝ} {φ ω m : ℝ}

theorem one_step (hφ : 0 < φ) (hω : 0 ≤ ω) (hm : 0 ≤ m) (hρ : ∀ y ∈ Y, 0 < ρ y)
    (h₁ : ∀ y ∈ Y, ρ y ≤ 1 + D y) (h₂ : ∀ y ∈ Y, (ρ y)⁻¹ ≤ 1 + D y)
    (hone : φ + ω * (Y.card + m) = 1) (hsmall : ω * m ≤ 1 / 2) :
    φ + ω * ∑ y ∈ Y, ρ y ≤ 1 + (2 * (ω * m) + (1 + 6 * (ω * m)) * (ω * ∑ y ∈ Y, D y)) ∧
    (φ + ω * ∑ y ∈ Y, ρ y)⁻¹ ≤ 1 + (2 * (ω * m) + (1 + 6 * (ω * m)) * (ω * ∑ y ∈ Y, D y)) := by
  have hD : ∀ y ∈ Y, 0 ≤ D y := by
    intro y hy
    rcases le_total 1 (ρ y) with h | h
    · linarith [h₁ y hy]
    · linarith [h₂ y hy, (one_le_inv₀ (hρ y hy)).mpr h]
  set S := ω * ∑ y ∈ Y, D y with hS
  have hS0 : 0 ≤ S := mul_nonneg hω (sum_nonneg hD)
  set e := ω * m with he
  have he0 : 0 ≤ e := mul_nonneg hω hm
  have hcard : ω * Y.card = 1 - φ - e := by rw [he]; linarith
  constructor
  · have h : ω * ∑ y ∈ Y, ρ y ≤ ω * Y.card + S := by
      rw [hS, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hω
      refine (sum_le_sum h₁).trans_eq ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    nlinarith
  · set X := φ + ω * ∑ y ∈ Y, ρ y with hX
    have hXpos : 0 < X := add_pos_of_pos_of_nonneg hφ (mul_nonneg hω (sum_nonneg fun y hy => (hρ y hy).le))
    set a := 1 - e with ha
    have ha2 : 1 / 2 ≤ a := by rw [ha]; linarith
    have hapos : 0 < a := by linarith
    -- tangent line at c = a / X
    have hterm : ∀ y ∈ Y, 2 * (a / X) - (a / X) ^ 2 * ρ y ≤ 1 + D y := by
      intro y hy
      refine le_trans ?_ (h₂ y hy)
      have hp := hρ y hy
      rw [← sub_nonneg]
      have : (ρ y)⁻¹ - (2 * (a / X) - (a / X) ^ 2 * ρ y) = ((a / X) * ρ y - 1) ^ 2 / ρ y := by
        field_simp
        ring
      rw [this]
      positivity
    have hsum : 2 * (a / X) * (ω * Y.card) - (a / X) ^ 2 * (X - φ) ≤ ω * Y.card + S := by
      have h := mul_le_mul_of_nonneg_left (sum_le_sum hterm) hω
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
        mul_add, ← hS] at h
      have hx : X - φ = ω * ∑ y ∈ Y, ρ y := by rw [hX]; ring
      rw [hx]
      linarith
    have hphi : φ * (2 * (a / X) - (a / X) ^ 2) ≤ φ := by
      have : 2 * (a / X) - (a / X) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a / X - 1)]
      nlinarith
    have hkey : a ^ 2 / X ≤ a + S := by
      have h1 : (a / X) ^ 2 * X = a ^ 2 / X := by field_simp
      have h2 : a / X * a = a ^ 2 / X := by ring
      have h3 : ω * Y.card = a - φ := by rw [hcard, ha]; ring
      rw [h3] at hsum
      nlinarith
    have hinv : X⁻¹ ≤ (a + S) / a ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc X⁻¹ * a ^ 2 = a ^ 2 / X := by ring
        _ ≤ a + S := hkey
    refine hinv.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have he2 : e ≤ 1 / 2 := hsmall
    have hA : a ≤ (1 + 2 * e) * a ^ 2 := by
      have : 1 ≤ (1 + 2 * e) * a := by rw [ha]; nlinarith
      nlinarith
    have hB : 1 ≤ (1 + 6 * e) * a ^ 2 := by
      rw [ha]
      nlinarith [mul_nonneg he0 (sub_nonneg.mpr he2), mul_nonneg (mul_nonneg he0 he0) (sub_nonneg.mpr he2)]
    nlinarith [mul_le_mul_of_nonneg_right hB hS0]

end GrayFine
