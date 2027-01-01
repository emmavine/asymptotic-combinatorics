module

public import ProperPlex.Phases.Logarithmic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The packing bounds lie below the threshold for transitivity -/

@[expose] public section

noncomputable section

namespace ProperPlex

variable {n : ℕ} {K : ℝ}

theorem phase_linear_le_quadratic (n : ℕ) :
    phasec * n ≤ phasec * (n : ℝ) ^ 2 := by
  apply mul_le_mul_of_nonneg_left _ phasec_pos.le
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n

/-- The fifth term of the exponential series suffices at the very same threshold. -/
theorem phase_log_le_quadratic (hK : 1 ≤ K) (hn : phaseLogOrder K ≤ n) :
    K * n * Real.log n ≤ phasec * (n : ℝ) ^ 2 := by
  have hn' := (phaseOrder_le_phaseLogOrder K).trans hn
  have hn'' : 0 < n := lt_of_lt_of_le (by decide : 0 < phaseOrder) hn'
  have hp : (0 : ℝ) < n := by exact_mod_cast hn''
  have hkp : 0 ≤ K := zero_le_one.trans hK
  have hl := zero_le_one.trans (Phases.log_lower hn')
  have he := Real.pow_div_factorial_le_exp (Real.log n) hl 5
  rw [Real.exp_log hp] at he
  norm_num [Nat.factorial] at he
  have hu : 2 * phaseScale K ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans hn)
  have h₁ := pow_le_pow_left₀ (by positivity) hu 4
  unfold phaseScale phaseC at h₁
  have h₂ : (10 ^ 12 * K : ℝ) ^ 5 * 120 ≤ (n : ℝ) ^ 4 := by
    have h₃ := pow_le_pow_right₀ hK (show 5 ≤ 8 by decide)
    linarith only [h₁, h₃, pow_nonneg hkp 5]
  have h₄ : (10 ^ 12 * K : ℝ) * Real.log n ≤ (n : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) hp.le
    rw [mul_pow]
    have h₅ := mul_le_mul_of_nonneg_left he (pow_nonneg (by positivity : 0 ≤ 10 ^ 12 * K) 5)
    have h₆ := mul_le_mul_of_nonneg_right h₂ hp.le
    linarith only [h₅, h₆]
  unfold phasec
  linarith only [mul_le_mul_of_nonneg_right h₄ hp.le]

end ProperPlex

end
