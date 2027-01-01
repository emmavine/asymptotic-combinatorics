module

public import SpectralFactors.Upper.Skeleton

@[expose] public section

/-! The accumulated factorial error is logarithmic squared. -/

namespace SpectralFactors.Upper

open Finset Real
open scoped Classical

noncomputable section

lemma factorial_upper {n : ℕ} (hn : 1 ≤ n) :
    log n.factorial ≤ n * log n - n + (1 + log n) := by
  have h := Real.sum_log_le (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial] at h
  linarith

lemma cost_point {d i : ℕ} (hi : i ∈ range d) :
    log (i + 1).factorial / ((i : ℝ) + 1) ≤
      log ((i : ℝ) + 1) - 1 + (1 + log d) * ((i : ℝ) + 1)⁻¹ := by
  have hp : (0 : ℝ) < i + (1 : ℝ) := by positivity
  have h₁ := factorial_upper (n := i + 1) (by omega)
  push_cast at h₁
  have h₂ := Real.log_le_log hp (show (i : ℝ) + 1 ≤ d by
    exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi))
  rw [div_le_iff₀ hp,add_mul,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
  linarith

theorem cost_log {d : ℕ} (hd : 1 ≤ d) :
    cost d ≤ d * (log d - 2) + 2 * (1 + log d) ^ 2 := by
  have hh : (∑ i ∈ range d, ((i : ℝ) + 1)⁻¹) ≤ 1 + log d := by
    have := harmonic_le_one_add_log d
    unfold harmonic at this
    push_cast at this
    exact this
  have hn := Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd)
  have he := sum_le_sum (s := range d) (fun _ hi => cost_point hi)
  rw [sum_add_distrib, sum_sub_distrib, Real.sum_log_add_one_eq_log_factorial,
    sum_const, card_range, nsmul_eq_mul, ← mul_sum] at he
  unfold cost
  nlinarith [factorial_upper hd,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ 1 + log d by linarith)]

lemma log_square {x : ℝ} (hx : 1 ≤ x) :
    2 * (1 + log x) ^ 2 ≤ 32 * (x * x ^ (-(1 / 2 : ℝ))) := by
  have hp : 0 < x := by linarith
  have hu := Real.log_le_sub_one_of_pos
    (show 0 < x ^ ((1:ℝ)/4) by positivity)
  rw [Real.log_rpow hp] at hu
  have hh : 1 + log x ≤ 4 * x ^ ((1:ℝ)/4) := by linarith
  have hh' := pow_le_pow_left₀ (show 0 ≤ 1 + log x by linarith [Real.log_nonneg hx]) hh 2
  have hpow : (x ^ ((1:ℝ)/4)) ^ 2 = x * x ^ (-(1/2:ℝ)) := by
    rw [← Real.rpow_mul_natCast hp.le]
    conv_rhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hp]
    norm_num
  rw [mul_pow,hpow] at hh'
  linarith

theorem estimate : Estimate := by
  intro d hd
  refine (cost_log hd).trans ?_
  linarith [log_square (show (1:ℝ) ≤ d by exact_mod_cast hd)]

end

end SpectralFactors.Upper
