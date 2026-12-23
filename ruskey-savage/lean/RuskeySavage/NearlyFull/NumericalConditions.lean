module

public import Mathlib

@[expose] public section

/-!
# Few free edges in one direction, step 9: the numerical conditions

All conditions used in the previous files hold for large `n` when the poor direction has fewer than
`2^{n/1000}` free edges.
-/

namespace Combined.FewHoles

open Filter

/-- The numerical conditions. `m` is the number of free edges of the poor direction, `L` bounds the number of
labels of each region, `τ` the size of the core, `k` is the number of allowed neighbours and `u` the number
of available ones. -/
structure Num (n L τ k u : ℕ) : Prop where
  ku : k ≤ u
  col : ∀ C ≤ τ, ((2 * C : ℕ) : ℝ) * (7 / 8) ^ (u - 2 * k) * 2 ^ (2 * k) < 1
  peel : ∀ C ≤ τ, 2 * Real.logb 2 C < k
  hall : ∀ a ≤ n, ∀ g ≤ L, 3 * Real.logb 2 (3 * ((8 * a * τ) * g + 2 * τ : ℕ)) < k
  big : ∀ a ≤ n, (n - 2) / 2 ≤ a → 6 * (4 * a * τ) < 2 ^ a
  lab : ∀ a, (n - 2) / 2 ≤ a → ∀ g ≤ L, g < 2 ^ a

/-- A linear function is eventually below the exponential. -/
lemma linear_le_exp : ∀ᶠ n : ℕ in atTop, 100 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ((1 / 10000 : ℝ) * n) := by
  set b : ℝ := (2 : ℝ) ^ (1 / 10000 : ℝ) with hb
  have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) (by norm_num)
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 1 hb1)
  have h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 1 / b ^ n < 1 / 200 := h1.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h2, eventually_ge_atTop 1] with n hn hn1
  have hbn : 0 < b ^ n := by positivity
  have h3 : (2 : ℝ) ^ ((1 / 10000 : ℝ) * n) = b ^ n := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [pow_one, div_lt_iff₀ hbn] at hn
  have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [h3]
  linarith

theorem numbers : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) < (2 : ℝ) ^ ((1 / 1000 : ℝ) * n) →
    Num n (2 * m * (n + 1)) (2 * (2 * m * (n + 1)) ^ 2) (n / 80) ((n - 2) / 2 / 2 - 1) := by
  filter_upwards [linear_le_exp, eventually_ge_atTop 2000] with n hpoly hn m hm
  set x : ℝ := (n : ℝ) with hx
  have hx0 : (2000 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hn
  have two : (1 : ℝ) < 2 := by norm_num
  have hP : (0 : ℝ) < (2 : ℝ) ^ ((1 / 10000 : ℝ) * x) := by positivity
  set L := 2 * m * (n + 1) with hL
  have hL1 : (L : ℝ) ≤ (2 : ℝ) ^ ((11 / 10000 : ℝ) * x) := by
    have h1 : (L : ℝ) = m * (2 * (x + 1)) := by rw [hL]; push_cast; ring
    have h2 : 2 * (x + 1) ≤ (2 : ℝ) ^ ((1 / 10000 : ℝ) * x) := by linarith
    have h3 : (2 : ℝ) ^ ((11 / 10000 : ℝ) * x) =
        (2 : ℝ) ^ ((1 / 1000 : ℝ) * x) * (2 : ℝ) ^ ((1 / 10000 : ℝ) * x) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [h1, h3]
    exact mul_le_mul hm.le h2 (by linarith) (by positivity)
  set X : ℝ := (2 : ℝ) ^ ((11 / 10000 : ℝ) * x) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow (by norm_num) (by linarith)
  set τ := 2 * L ^ 2 with hτ
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hτ1 : (τ : ℝ) ≤ 2 * X ^ 2 := by
    rw [hτ]; push_cast
    have := pow_le_pow_left₀ hL0 hL1 2
    linarith
  have hX2 : X ^ 2 = (2 : ℝ) ^ ((22 / 10000 : ℝ) * x) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have hX3 : X ^ 3 = (2 : ℝ) ^ ((33 / 10000 : ℝ) * x) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have hτ2 : (τ : ℝ) ≤ (2 : ℝ) ^ (1 + (22 / 10000 : ℝ) * x) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, ← hX2]; exact hτ1
  have hk1 : x / 80 - 1 ≤ ((n / 80 : ℕ) : ℝ) := by
    have h1 : n ≤ 80 * (n / 80) + 79 := by omega
    have h2 : x ≤ 80 * ((n / 80 : ℕ) : ℝ) + 79 := by rw [hx]; exact_mod_cast h1
    linarith
  have hk2 : ((n / 80 : ℕ) : ℝ) ≤ x / 80 := by
    have h1 : 80 * (n / 80) ≤ n := by omega
    have h2 : 80 * ((n / 80 : ℕ) : ℝ) ≤ x := by rw [hx]; exact_mod_cast h1
    linarith
  have hlog : ∀ (y e : ℝ), 0 ≤ y → 0 ≤ e → y ≤ (2 : ℝ) ^ e → Real.logb 2 y ≤ e := by
    intro y e hy he h
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.logb_zero]; exact he
    · exact (Real.logb_le_iff_le_rpow two h0).2 h
  have ha1 : ∀ a : ℕ, (n - 2) / 2 ≤ a → (x - 3) / 2 ≤ a := by
    intro a ha
    have h1 : n ≤ 2 * a + 3 := by omega
    have h2 : x ≤ 2 * a + 3 := by rw [hx]; exact_mod_cast h1
    linarith
  refine ⟨by omega, fun C hC => ?_, fun C hC => ?_, fun a ha g hg => ?_, fun a ha ha' => ?_,
    fun a ha g hg => ?_⟩
  · -- the colouring
    set w := (n - 2) / 2 / 2 - 1 - 2 * (n / 80) with hw
    have h1 : (2 * C : ℕ) ≤ (2 : ℝ) ^ (2 + (22 / 10000 : ℝ) * x) := by
      have h2 : (C : ℝ) ≤ τ := by exact_mod_cast hC
      have h3 : (2 : ℝ) ^ (2 + (22 / 10000 : ℝ) * x) = 2 * (2 : ℝ) ^ (1 + (22 / 10000 : ℝ) * x) := by
        rw [show (2 : ℝ) + (22 / 10000 : ℝ) * x = 1 + (1 + (22 / 10000 : ℝ) * x) by ring,
          Real.rpow_add (by norm_num), Real.rpow_one]
      rw [h3]; push_cast; linarith
    have h4 : (7 / 8 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 6) : ℝ) := by
      have h5 : ((2 : ℝ) ^ (-(1 / 6) : ℝ)) ^ 6 = 1 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (-(1 / 6) : ℝ) * ((6 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        norm_num
      refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
      rw [h5]; norm_num
    have h6 : (7 / 8 : ℝ) ^ w ≤ (2 : ℝ) ^ (-(1 / 6) * (w : ℝ)) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by norm_num) h4 w
    have h7 : (2 : ℝ) ^ (2 * (n / 80)) = (2 : ℝ) ^ (2 * ((n / 80 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    have h8 : x / 4 - 9 / 4 - x / 40 ≤ w := by
      have h9 : n ≤ 4 * (w + 2 * (n / 80)) + 9 := by omega
      have h10 : x ≤ 4 * (w + 2 * ((n / 80 : ℕ) : ℝ)) + 9 := by rw [hx]; exact_mod_cast h9
      linarith
    calc ((2 * C : ℕ) : ℝ) * (7 / 8) ^ w * 2 ^ (2 * (n / 80))
        ≤ (2 : ℝ) ^ (2 + (22 / 10000 : ℝ) * x) * (2 : ℝ) ^ (-(1 / 6) * (w : ℝ)) *
            (2 : ℝ) ^ (2 * ((n / 80 : ℕ) : ℝ)) := by
          rw [h7]
          exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h6 (by positivity) (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ (2 + (22 / 10000 : ℝ) * x + -(1 / 6) * (w : ℝ) + 2 * ((n / 80 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg two (by linarith)
  · -- the ranking
    have h1 : (C : ℝ) ≤ (2 : ℝ) ^ (1 + (22 / 10000 : ℝ) * x) :=
      (by exact_mod_cast hC : (C : ℝ) ≤ τ).trans hτ2
    have h2 := hlog C _ (Nat.cast_nonneg C) (by linarith) h1
    linarith
  · -- the matching: small sets
    have h1 : (3 * ((8 * a * τ) * g + 2 * τ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((34 / 10000 : ℝ) * x) := by
      have h2 : (a : ℝ) ≤ x := by rw [hx]; exact_mod_cast ha
      have h3 : (g : ℝ) ≤ X := (by exact_mod_cast hg : (g : ℝ) ≤ L).trans hL1
      have h4 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have h5 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      have h6 : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
      have h7 : (a : ℝ) * τ * g ≤ x * (2 * X ^ 2) * X :=
        mul_le_mul (mul_le_mul h2 hτ1 h6 (by linarith)) h3 h5 (by positivity)
      have h8 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
      have h9 : (2 : ℝ) ^ ((34 / 10000 : ℝ) * x) = (2 : ℝ) ^ ((1 / 10000 : ℝ) * x) * X ^ 3 := by
        rw [hX3, ← Real.rpow_add (by norm_num)]; congr 1; ring
      have h10 : 100 * (x + 1) * X ^ 3 ≤ (2 : ℝ) ^ ((1 / 10000 : ℝ) * x) * X ^ 3 :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
      rw [h9]
      push_cast
      nlinarith [pow_pos (lt_of_lt_of_le one_pos hX1) 3]
    have h2 := hlog _ _ (by positivity) (by linarith) h1
    linarith
  · -- the matching: large sets
    have h1 := ha1 a ha'
    have h2 : (a : ℝ) ≤ x := by rw [hx]; exact_mod_cast ha
    have h6 : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
    have h3 : ((6 * (4 * a * τ) : ℕ) : ℝ) < ((2 ^ a : ℕ) : ℝ) := by
      push_cast
      have h4 : (a : ℝ) * τ ≤ x * (2 * X ^ 2) := mul_le_mul h2 hτ1 h6 (by linarith)
      have h5 : 100 * (x + 1) * X ^ 2 ≤ (2 : ℝ) ^ ((1 / 10000 : ℝ) * x) * X ^ 2 :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
      have h7 : (2 : ℝ) ^ ((1 / 10000 : ℝ) * x) * X ^ 2 = (2 : ℝ) ^ ((23 / 10000 : ℝ) * x) := by
        rw [hX2, ← Real.rpow_add (by norm_num)]; congr 1; ring
      have h8 : (2 : ℝ) ^ ((23 / 10000 : ℝ) * x) < (2 : ℝ) ^ (a : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt two (by linarith)
      rw [Real.rpow_natCast] at h8
      rw [h7] at h5
      nlinarith [pow_pos (lt_of_lt_of_le one_pos hX1) 2]
    exact_mod_cast h3
  · have h1 := ha1 a ha
    have h2 : (g : ℝ) < ((2 ^ a : ℕ) : ℝ) := by
      push_cast
      have h3 : (g : ℝ) ≤ X := (by exact_mod_cast hg : (g : ℝ) ≤ L).trans hL1
      have h8 : X < (2 : ℝ) ^ (a : ℝ) := Real.rpow_lt_rpow_of_exponent_lt two (by linarith)
      rw [Real.rpow_natCast] at h8
      linarith
    exact_mod_cast h2

end Combined.FewHoles
