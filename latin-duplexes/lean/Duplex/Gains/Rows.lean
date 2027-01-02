module

public import PerfectCovers.Full.Remainder

@[expose] public section

/-!
# A gain on every row

Adapted from `PerfectCovers.Full.Gain` and `Remainder`, which keep the gain of one row only. Here no row belongs to an
isolated pair of equal triples and every row gains `R ^ (1/6)`.
-/

namespace Duplex.Gains
open Finset NearTransversals NearTransversals.Reveal PerfectCovers PerfectCovers.Full
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {n : ℕ} {β R : ℝ} {D : L → ℝ} {k : I → ℕ} {μ : I → Finset L → ℝ} {A : I → Finset L}

theorem every_score (h : Charge β R D) (ha : Wide A) (ht : ∀ i, ¬Twin A i) :
    (β⁻¹) ^ (2 * Fintype.card I) * Real.exp (Real.log R / 6) ^ Fintype.card I ≤
      𝔼 σ : Ranking I, Real.exp (∑ i, degreeScore β R A σ i) := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  have hp := inv_pos.mpr h.pos
  have he := sum_le_sum (s := univ) fun i _ => mean_score h ha i
  simp only [flag_pos (ht _), one_mul] at he
  rw [sum_const, card_univ, nsmul_eq_mul, ← expect_sum_comm] at he
  have hb := (Real.exp_le_exp.mpr he).trans (exp_expect_le _)
  refine le_trans (le_of_eq ?_) hb
  have h2 : Real.exp (2 * Real.log β⁻¹) = (β⁻¹) ^ 2 := by rw [two_mul, Real.exp_add, Real.exp_log hp, pow_two]
  rw [mul_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, h2, ← pow_mul]

theorem every_payment (h : Charge β R D) (ha : Wide A) (ht : ∀ i, ¬Twin A i) :
    ((β⁻¹) ^ (2 * Fintype.card I) * Real.exp (Real.log R / 6) ^ Fintype.card I) * soloProduct β D A ≤
      16 ^ Fintype.card I * (𝔼 σ : Ranking I, ∏ i, scanCost β R D σ A i) := by
  have hp : 0 ≤ soloProduct β D A := prod_nonneg fun _ _ => h.weight_nonneg _
  refine (mul_le_mul_of_nonneg_right (every_score h ha ht) hp).trans ?_
  rw [expect_mul, mul_expect]
  exact expect_le_expect fun σ _ => score_payment h ha σ

/-- The product of the charges of the simple letters, when no row belongs to an isolated pair. -/
def free (β : ℝ) (D : L → ℝ) (A : I → Finset L) : ℝ := if Wide A ∧ ∀ i, ¬Twin A i then soloProduct β D A else 0

theorem free_sum (h : ∀ i, Law n R (k i) (μ i)) (b : SmallBudget n (Fintype.card I) β R D) :
    ∑ A, mass μ A * free β D A ≤
      (2 ^ 20 : ℝ) ^ Fintype.card I * β ^ (2 * Fintype.card I) / Real.exp (Real.log R / 6) ^ Fintype.card I := by
  have ht := mul_le_mul_of_nonneg_left (average_scan_bound h b) (show (0 : ℝ) ≤ 16 ^ Fintype.card I by positivity)
  rw [← mul_pow, show (16 : ℝ) * 65536 = 2 ^ 20 by norm_num] at ht
  have he : ((β⁻¹) ^ (2 * Fintype.card I) * Real.exp (Real.log R / 6) ^ Fintype.card I) *
      (∑ A, mass μ A * free β D A) ≤ (2 ^ 20 : ℝ) ^ Fintype.card I := by
    refine le_trans ?_ ht
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun A _ => ?_
    rw [mul_left_comm _ (mass μ A), mul_left_comm (16 ^ _) (mass μ A)]
    refine mul_le_mul_of_nonneg_left ?_ (mass_pos h _)
    rw [free]
    split_ifs with ha
    · exact every_payment b.toCharge ha.1 ha.2
    · rw [mul_zero]
      exact mul_nonneg (by positivity) (expect_nonneg fun σ _ =>
        prod_nonneg fun i _ => unitCost_nonneg b.toCharge _ _)
  have hp := b.pos
  rw [inv_pow, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at he
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact he

end

end Duplex.Gains
