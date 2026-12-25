module

public import LargeDegrees.Spectral.Fourier
public import BoundedDegree.Stirling

@[expose] public section

/-!
# The lower bound of `B(s,d)` by Stirling's formula

`B(s,d) ≥ c e^{N H/2} (2π Λ s)^(-N/2) e^{-N/(12 Λ s)}`.
-/

namespace LargeDegrees.Spectral

open Finset BoundedDegree BoundedDegree.Local
open scoped Classical Real

noncomputable section

variable {N s d : ℕ}

/-- `log W(s)` (as in `BoundedDegree.Local.log_W`). -/
lemma log_W' (N s : ℕ) : Real.log (W N s) = N * (Real.log s.factorial - (s : ℝ) / 2 * Real.log s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [W]
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hf : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  rw [W, Real.log_pow, Real.log_div hf.ne' (Real.rpow_pos_of_pos hs' _).ne', Real.log_rpow hs']

lemma stirErr_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ stirErr n := le_trans (by positivity) (le_stirErr hn)

/-- `Λ s = d (s - d) / s`. -/
lemma Lam_mul (hd1 : 1 ≤ d) (hds : d < s) : Lam s d * s = d * ((s - d : ℕ) : ℝ) / s := by
  have hs : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  rw [Nat.cast_sub hds.le, Lam]; field_simp

lemma Lam_pos (hd1 : 1 ≤ d) (hds : d < s) : 0 < Lam s d * s := by
  rw [Lam_mul hd1 hds]
  have h1 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h2 : (0 : ℝ) < d := by exact_mod_cast hd1
  have h3 : (0 : ℝ) < (s - d : ℕ) := by exact_mod_cast (by omega : 0 < s - d)
  positivity

lemma Lam_le (s d : ℕ) : Lam s d ≤ 1 / 4 := by
  unfold Lam; nlinarith [sq_nonneg ((d : ℝ) / s - 1 / 2)]

/-- `log (s!/(d! (s-d)!)) ≥ H - (1/2) log (2π Λ s) - 1/(12 Λ s)`. -/
lemma log_choose_ge (hd1 : 1 ≤ d) (hds : d < s) :
    Hs s d - 1 / 2 * Real.log (2 * π * (Lam s d * s)) - 1 / (12 * (Lam s d * s))
      ≤ Real.log s.factorial - Real.log d.factorial - Real.log (s - d).factorial := by
  have hs : 0 < s := by omega
  have hb : 0 < s - d := by omega
  have h1 := log_factorial_eq hs
  have h2 := log_factorial_eq hd1
  have h3 := log_factorial_eq hb
  have k1 := stirErr_nonneg hs
  have k2 := stirErr_le hd1
  have k3 := stirErr_le hb
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  have hb' : (0 : ℝ) < (s - d : ℕ) := by exact_mod_cast hb
  have hsum : (s : ℝ) = d + (s - d : ℕ) := by exact_mod_cast (by omega : s = d + (s - d))
  rw [Lam_mul hd1 hds, h1, h2, h3, Hs]
  set b : ℝ := ((s - d : ℕ) : ℝ)
  have e1 : 1 / (12 * (d * b / s)) = 1 / (12 * d) + 1 / (12 * b) := by
    rw [hsum]; field_simp; ring
  have hπ := Real.pi_pos
  have e2 : Real.log (2 * π * (d * b / s)) = Real.log 2 + Real.log π + Real.log d + Real.log b - Real.log s := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero hπ.ne',
      Real.log_div (by positivity) hs'.ne', Real.log_mul hd'.ne' hb'.ne']
    ring
  rw [e1, e2, Real.log_sqrt hπ.le, Real.log_mul two_ne_zero hs'.ne', Real.log_mul two_ne_zero hd'.ne',
    Real.log_mul two_ne_zero hb'.ne']
  have e3 : (s : ℝ) * (Real.log s - 1) = s * Real.log s - d - b := by rw [mul_sub]; linarith
  rw [e3]
  linarith

/-- **Lower bound of `B(s,d)`.** -/
theorem Bf_ge (hd1 : 1 ≤ d) (hds : d < s) :
    cc * (Real.exp (N * Hs s d / 2) * ((√(2 * π * (Lam s d * s)))⁻¹ * Real.exp (-(1 / (12 * (Lam s d * s))))) ^ N)
      ≤ Bf N s d := by
  have hL := Lam_pos hd1 hds
  have hπ := Real.pi_pos
  have h1 := log_choose_ge hd1 hds
  have hB : Bf N s d = cc * (W N s / (W N d * W N (s - d))) := by rw [Bf, mul_div_assoc]
  rw [hB]
  refine mul_le_mul_of_nonneg_left ?_ cc_pos.le
  have p1 := W_pos N s
  have p2 := W_pos N d
  have p3 := W_pos N (s - d)
  rw [← Real.exp_log (div_pos p1 (mul_pos p2 p3)), Real.log_div p1.ne' (mul_pos p2 p3).ne',
    Real.log_mul p2.ne' p3.ne', log_W', log_W', log_W']
  have e1 : (√(2 * π * (Lam s d * s)))⁻¹ = Real.exp (-(1 / 2 * Real.log (2 * π * (Lam s d * s)))) := by
    rw [Real.exp_neg, one_div_mul_eq_div, ← Real.log_sqrt (by positivity),
      Real.exp_log (Real.sqrt_pos.2 (by positivity))]
  rw [e1, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) N)
  have e2 : (N : ℝ) * (Real.log s.factorial - s / 2 * Real.log s) - (N * (Real.log d.factorial - d / 2 * Real.log d)
      + N * (Real.log (s - d).factorial - ((s - d : ℕ) : ℝ) / 2 * Real.log ((s - d : ℕ) : ℝ)))
      = N * (Real.log s.factorial - Real.log d.factorial - Real.log (s - d).factorial) - N * Hs s d / 2 := by
    rw [Hs]; ring
  rw [e2]
  linarith

end

end LargeDegrees.Spectral
