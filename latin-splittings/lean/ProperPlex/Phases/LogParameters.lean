module

public import ProperPlex.Phases.Gauges
public import ProperPlex.Phases.ChoiceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit parameters for the logarithmic energy threshold -/

@[expose] public section

noncomputable section

namespace ProperPlex

/-- Coefficient of log n in the chosen tensor degree. -/
def phaseScale (K : ℝ) : ℝ := 60 * phaseC * K

def phaseLogC (K : ℝ) : ℝ := phaseScale K + 2

def phaseLogOrder (K : ℝ) : ℕ := max phaseOrder ⌈2 * phaseScale K ^ 2⌉₊

theorem phaseLogC_pos {K : ℝ} (hK : 1 ≤ K) : 0 < phaseLogC K := by
  unfold phaseLogC phaseScale phaseC
  linarith

namespace Phases

variable {n r N : ℕ} {K : ℝ}

theorem log_lower (hn : phaseOrder ≤ n) : 1 ≤ Real.log n := by
  have hn' : 3 ≤ n := le_trans (by decide : 3 ≤ phaseOrder) hn
  have hn'' : (3 : ℝ) ≤ n := by exact_mod_cast hn'
  exact (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < n)).mpr
    (Real.exp_one_lt_three.le.trans hn'')

/-- Bounding log n by the square root of twice n avoids a limiting argument. -/
theorem degree_le (hK : 1 ≤ K) (hn : phaseLogOrder K ≤ n) :
    ⌈phaseScale K * Real.log n⌉₊ ≤ n := by
  have ht := le_trans (le_max_left _ _) hn
  have hu : 2 * phaseScale K ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans hn)
  have hl := log_lower ht
  have hp : (0 : ℝ) < n := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < phaseOrder) ht
  have he := Real.pow_div_factorial_le_exp (Real.log n) (show 0 ≤ Real.log n by linarith) 2
  rw [Real.exp_log hp] at he
  norm_num at he
  have hsq : (phaseScale K * Real.log n) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [mul_pow]
    have h₁ := mul_le_mul_of_nonneg_left he (sq_nonneg (phaseScale K))
    have h₂ := mul_le_mul_of_nonneg_right hu hp.le
    linarith only [h₁, h₂]
  apply Nat.ceil_le.mpr
  nlinarith only [hsq, hp]

theorem log_degree (hK : 1 ≤ K) (hn : phaseLogOrder K ≤ n) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ n ∧
      12 * (phaseC * (4 * (K * n * Real.log n) + 1)) ≤ (n : ℝ) * r ∧
      (r : ℝ) + 1 ≤ phaseLogC K * Real.log n := by
  let r := ⌈phaseScale K * Real.log n⌉₊
  have ht := le_trans (le_max_left _ _) hn
  have hN : 1 ≤ n := le_trans (by decide : 1 ≤ phaseOrder) ht
  have hN' : (1 : ℝ) ≤ n := by exact_mod_cast hN
  have hl := log_lower ht
  have hs : 1 ≤ phaseScale K := by unfold phaseScale phaseC; linarith
  have hr : phaseScale K * Real.log n ≤ (r : ℝ) := Nat.le_ceil _
  have hor : 1 ≤ (r : ℝ) := (one_le_mul_of_one_le_of_one_le hs hl).trans hr
  refine ⟨r, by exact_mod_cast hor, degree_le hK hn, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n)
    have hprod := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hN') hl
    unfold phaseScale phaseC at hh
    unfold phaseC
    linarith only [hh, hprod]
  · have hh : (r : ℝ) < phaseScale K * Real.log n + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by linarith) (by linarith))
    unfold phaseLogC
    linarith

theorem log_card_bound (hn : 2 ≤ n) (hl : (r : ℝ) + 1 ≤ phaseLogC K * Real.log n)
    (hN : N ≤ 2 * (n + r - 1).choose r) :
    (N : ℝ) ≤ Real.exp (phaseLogC K * (Real.log n) ^ 2) := by
  have hc : (n + r - 1).choose r ≤ n ^ r := by
    simpa only [show n + r - 1 + 1 - r = n by omega] using Nat.choose_le_sub_pow (n + r - 1) r
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ n)
  have hu : N ≤ n ^ (r + 1) := by
    rw [pow_succ, mul_comm]
    exact hN.trans (Nat.mul_le_mul hn hc)
  calc
    _ ≤ (n : ℝ) ^ (r + 1) := by exact_mod_cast hu
    _ = Real.exp (((r : ℝ) + 1) * Real.log n) := by
      rw [← Nat.cast_succ, Real.exp_nat_mul, Real.exp_log hn']
    _ ≤ _ := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right hl hlog).trans_eq (by ring))

end Phases

end ProperPlex

end
