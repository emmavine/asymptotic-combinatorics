module

public import RuskeySavage.Foundations

@[expose] public section

/-!
# Parameters of the proof

`s = 10⁻³`, `τ = n^{-s}`, `δ = τ⁶`, `w = 1 - 10 δ`, `κ = s/100 = 10⁻⁵`, `n^κ ≤ K < 2 n^κ` with `K` a power
of two, `q = 1/K`, `ζ = q^{1/3}`. There is a single definition per parameter.

Convention for "`n` large": `∃ n₀ : ℕ, ∀ n ≥ n₀`. The exponents are real numbers, and `n^{-B}` is written
`(n : ℝ) ^ (-B)`.
-/

set_option linter.deprecated false

namespace Combined

/-- `τ = n^{-1/1000}`. -/
noncomputable def tauP (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 1000 : ℝ))

/-- `δ = τ⁶ = n^{-6/1000}`. -/
noncomputable def deltaP (n : ℕ) : ℝ := tauP n ^ 6

/-- `w = 1 - 10 δ`. -/
noncomputable def wP (n : ℕ) : ℝ := 1 - 10 * deltaP n

/-- `K`: the least power of two that is at least `n^κ`, `κ = 10⁻⁵`. -/
noncomputable def KP (n : ℕ) : ℕ := 2 ^ ⌈(1 / 100000 : ℝ) * Real.logb 2 n⌉₊

/-- Mesh of the grid `q = 1/K`. -/
noncomputable def qP (n : ℕ) : ℝ := 1 / (KP n : ℝ)

/-- `ζ = q^{1/3}`. -/
noncomputable def zetaP (n : ℕ) : ℝ := qP n ^ (1 / 3 : ℝ)

/-! ## Checks -/

/-- Check: `n^κ ≤ K < 2 n^κ`. -/
theorem KP_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 100000 : ℝ) ≤ KP n ∧ (KP n : ℝ) < 2 * (n : ℝ) ^ (1 / 100000 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ (1 / 100000 : ℝ) * Real.logb 2 n :=
    mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))
  have h2 : (n : ℝ) ^ (1 / 100000 : ℝ) = (2 : ℝ) ^ ((1 / 100000 : ℝ) * Real.logb 2 n) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn0]
  have hK : (KP n : ℝ) = (2 : ℝ) ^ ((⌈(1 / 100000 : ℝ) * Real.logb 2 n⌉₊ : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; simp [KP]
  rw [h2, hK]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  · calc (2 : ℝ) ^ ((⌈(1 / 100000 : ℝ) * Real.logb 2 n⌉₊ : ℕ) : ℝ)
        < (2 : ℝ) ^ ((1 / 100000 : ℝ) * Real.logb 2 n + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.ceil_lt_add_one hl)
      _ = 2 * (2 : ℝ) ^ ((1 / 100000 : ℝ) * Real.logb 2 n) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]

lemma KP_pos (n : ℕ) : (0 : ℝ) < KP n := by
  have : 0 < KP n := pow_pos (by norm_num) _
  exact_mod_cast this

lemma qP_pos (n : ℕ) : 0 < qP n := one_div_pos.2 (KP_pos n)

/-- Check: `n^{-κ}/2 < q ≤ n^{-κ}`. -/
theorem qP_bounds {n : ℕ} (hn : 1 ≤ n) :
    qP n ≤ (n : ℝ) ^ (-(1 / 100000 : ℝ)) ∧ (n : ℝ) ^ (-(1 / 100000 : ℝ)) < 2 * qP n := by
  obtain ⟨h1, h2⟩ := KP_bounds hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) ^ (1 / 100000 : ℝ) := Real.rpow_pos_of_pos hn0 _
  rw [Real.rpow_neg hn0.le, qP]
  constructor
  · rw [one_div]; exact inv_anti₀ hp h1
  · rw [mul_one_div, inv_eq_one_div, div_lt_div_iff₀ hp (KP_pos n), one_mul]
    exact h2

lemma qP_le_one (n : ℕ) : qP n ≤ 1 := by
  rw [qP, div_le_one (KP_pos n)]
  have : 1 ≤ KP n := Nat.one_le_two_pow
  exact_mod_cast this

lemma tauP_pos {n : ℕ} (hn : 1 ≤ n) : 0 < tauP n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

lemma deltaP_pos {n : ℕ} (hn : 1 ≤ n) : 0 < deltaP n := pow_pos (tauP_pos hn) 6

/-- Check: `δ = n^{-6/1000}`. -/
theorem deltaP_eq {n : ℕ} : deltaP n = (n : ℝ) ^ (-(6 / 1000 : ℝ)) := by
  rw [deltaP, tauP, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

end Combined
