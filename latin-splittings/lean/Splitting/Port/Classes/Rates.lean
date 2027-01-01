module

/- Adapted from ProperPlex/Classes/Rates.lean of the library ProperPlex. -/

public import Splitting.Port.Classes.Decomposition
public import ProperPlex.Probabilities.Eventual

/-! # Explicit constants for the phase classes -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Selection Probabilities

/-- All-cell energy of one component, as a multiple of n r. -/
def classRate (α K : ℝ) : ℝ := 1 + K / α ^ 2

/-- The factor 5 converts the working scale to log n. -/
def classLog (α K : ℝ) : ℝ := 5 * classRate α K

/-- Coefficient for both the packing and total distance estimates. -/
def classC (α : ℝ) (m : ℕ) (K : ℝ) : ℝ :=
  (m : ℝ) * (phaseLogC (classLog α K) + 8 * phaseC * classRate α K + 6) + 1

/-- Lower bound on the working scale. It works simultaneously for every colour. -/
def classOrder (α : ℝ) (_m : ℕ) (K : ℝ) : ℕ :=
  max (phaseLogOrder (classLog α K)) ⌈4 * classRate α K / phasec⌉₊

variable {α K : ℝ} {m n r : ℕ}

theorem classRate_one (α : ℝ) (hK : 1 ≤ K) : 1 ≤ classRate α K := by
  have hk := zero_le_one.trans hK
  unfold classRate
  exact le_add_of_nonneg_right (by positivity)

theorem classLog_one (α : ℝ) (hK : 1 ≤ K) : 1 ≤ classLog α K := by
  unfold classLog
  linarith only [classRate_one α hK]

theorem classC_pos (α : ℝ) (m : ℕ) (hK : 1 ≤ K) : 0 < classC α m K := by
  have h₁ := phaseLogC_pos (classLog_one α hK)
  have h₂ := zero_lt_one.trans_le (classRate_one α hK)
  have h₃ := phaseC_pos
  unfold classC
  positivity

theorem classC_distance (α : ℝ) (m : ℕ) (hK : 1 ≤ K) :
    (m : ℝ) * (8 * phaseC * classRate α K + 6) ≤ classC α m K := by
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (phaseLogC_pos (classLog_one α hK)).le
  unfold classC
  linarith only [h]

theorem classC_count (α : ℝ) (m : ℕ) (hK : 1 ≤ K) :
    (m : ℝ) * phaseLogC (classLog α K) ≤ classC α m K := by
  have h₁ := zero_lt_one.trans_le (classRate_one α hK)
  have h₂ := phaseC_pos
  have h : 0 ≤ (m : ℝ) * (8 * phaseC * classRate α K + 6) := by positivity
  unfold classC
  linarith only [h]

theorem class_log_order (hs : Scale n r) (hr : classOrder α m K ≤ r) :
    phaseLogOrder (classLog α K) ≤ n :=
  (le_max_left _ _).trans (hr.trans hs.r_le)

theorem class_short (hs : Scale n r) : (r : ℝ) ^ 10 ≤ phasec * n := by
  have hh := (phase_parameters hs).2.2
  exact le_trans (by exact_mod_cast hs.le_pow (show 10 ≤ 55 by decide)) hh

theorem class_quadratic (hs : Scale n r) (hr : classOrder α m K ≤ r) :
    4 * (classRate α K * n * r) ≤ phasec * (n : ℝ) ^ 2 := by
  have h₁ := (div_le_iff₀ phasec_pos).mp (Nat.ceil_le.mp ((le_max_right _ _).trans hr))
  have h₂ : (r : ℝ) ^ 2 ≤ n := by exact_mod_cast hs.pow_le (show 2 ≤ 1000 by decide)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (n : ℝ) * r)
  have h₄ := mul_le_mul_of_nonneg_right h₂
    (mul_nonneg phasec_pos.le (Nat.cast_nonneg (α := ℝ) n))
  linarith only [h₃, h₄]

theorem class_logarithmic (α : ℝ) (hK : 1 ≤ K) (hr : (r : ℝ) ≤ 5 * Real.log n) :
    classRate α K * n * r ≤ classLog α K * n * Real.log n := by
  have hp := zero_le_one.trans (classRate_one α hK)
  unfold classLog
  linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ classRate α K * n)]

end ProperPlex.Fourier

end
