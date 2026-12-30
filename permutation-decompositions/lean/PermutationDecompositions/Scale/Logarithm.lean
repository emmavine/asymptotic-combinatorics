module

public import PermutationDecompositions.Scale.Order

@[expose] public section

/-! Uniform small-set thresholds and comparison of powers. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Decomp Filter

namespace Scale

/-- The order on the right can be chosen independently of the graph. -/
theorem grow {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∃ k : ℕ, ∀ w : ℕ, k ≤ w → c ≤ (w : ℝ)^a := by
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact eventually_atTop.1 (ht.eventually (eventually_ge_atTop c))

theorem log_cost (P E : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ k : ℕ, ∀ w : ℕ, k ≤ w →
      4 * (P:ℝ) * Real.log (2 * (w:ℝ)^E) ≤ (w:ℝ)^(2*a) * Real.log 2 := by
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := grow ha (4 * P * (E+1:ℝ) / (a * Real.log 2))
  refine ⟨max 2 k,?_⟩
  intro w hw
  obtain ⟨hw',hk'⟩ := max_le_iff.mp hw
  have hwr : (2:ℝ) ≤ w := by exact_mod_cast hw'
  have hw0 : 0 < (w:ℝ) := by linarith
  have h := (div_le_iff₀ (by positivity)).mp (hk w hk')
  have hd : 4 * (P:ℝ) * (E+1:ℝ) / a ≤ (w:ℝ)^a * Real.log 2 := by
    rw [div_le_iff₀ ha]
    linarith
  have hl : Real.log (2 * (w:ℝ)^E) ≤ (E + 1:ℝ)*((w:ℝ)^a / a) := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    have he := Real.log_le_log (by norm_num) hwr
    have hu := Real.log_le_rpow_div hw0.le ha
    nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg E)]
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*(P:ℝ))).trans ?_
  rw [two_mul,Real.rpow_add hw0]
  have hb := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hw0.le a)
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

theorem transfer {a η : ℝ} {w d : ℕ} (ha : 0 < a) (he : η = 32*a)
    (hw : w ≤ d^8) : (w:ℝ)^(4*a) ≤ (d:ℝ)^η := by
  have hc : (w:ℝ) ≤ (d:ℝ)^8 := by exact_mod_cast hw
  refine (Real.rpow_le_rpow (by positivity) hc (by positivity : 0 ≤ 4*a)).trans ?_
  rw [← Real.rpow_natCast_mul (by positivity)]
  norm_num
  apply le_of_eq
  congr 1
  linarith

end Scale

end

end PermutationDecompositions
