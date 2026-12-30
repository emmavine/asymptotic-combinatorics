module

public import NearTransversals.LogScore

@[expose] public section

/-! A mixed bound for independent positive row measures, including rows of size two. -/

namespace NearTransversals.Reveal

open Finset Real
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    {β R : ℝ} {D : L → ℝ} {A : I → Finset L} {k : I → ℕ} {n : ℕ}
    {μ : I → Finset L → ℝ}

def chargeProduct (β : ℝ) (D : L → ℝ) (k : I → ℕ) (A : I → Finset L) :=
  ∏ i, isolatedWeight β D (isolated (k i) A i)

theorem Charge.fixed (h : Charge β R D) (ha : Ordinary k A) (σ : Ranking I) :
    exp (∑ i, score β R (k i) A σ i) * chargeProduct β D k A ≤
      16^Fintype.card I * ∏ i, localCost β R D k σ A i := by
  rw [exp_sum, chargeProduct, ← prod_mul_distrib,
    ← card_univ (α := I), ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (exp_pos _).le (h.weight_nonneg _)) ?_
  intro i _
  rw [h.exp_score, mul_assoc, mul_left_comm ((β⁻¹)^_)]
  exact h.local_bound (ha i) σ

theorem Charge.mixed (h : Charge β R D) (ha : Ordinary k A) :
    ((β⁻¹)^(∑ i, width (k i)) * exp (log R/6)^(∑ i, active (k i))) *
      chargeProduct β D k A ≤
      16^Fintype.card I * (𝔼 σ : Ranking I, ∏ i, localCost β R D k σ A i) := by
  have hp : 0 ≤ chargeProduct β D k A := prod_nonneg fun _ _ => h.weight_nonneg _
  refine (mul_le_mul_of_nonneg_right (h.lower ha) hp).trans ?_
  rw [expect_mul, mul_expect]
  exact expect_le_expect fun σ _ => h.fixed ha σ

theorem sum_charge (h : ∀ i, Law n R (k i) (μ i)) (b : Budget n (Fintype.card I) β R D) :
    ((β⁻¹)^(∑ i, width (k i)) * exp (log R/6)^(∑ i, active (k i))) *
      (∑ A, mass μ A * chargeProduct β D k A) ≤ (2^20:ℝ)^Fintype.card I := by
  have ht := mul_le_mul_of_nonneg_left (average_process_bound h b)
    (show (0:ℝ) ≤ 16^Fintype.card I by positivity)
  rw [← mul_pow, show (16:ℝ) * 65536 = 2^20 by norm_num] at ht
  refine le_trans ?_ ht
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun A _ => ?_
  rw [mul_left_comm _ (mass μ A), mul_left_comm (16^_) (mass μ A)]
  by_cases hm : mass μ A = 0
  · simp [hm]
  exact mul_le_mul_of_nonneg_left (b.toCharge.mixed (ordinary_of_mass h hm)) (mass_pos h _)

theorem mixed_average (h : ∀ i, Law n R (k i) (μ i))
    (b : Budget n (Fintype.card I) β R D) :
    ∑ A, mass μ A * chargeProduct β D k A ≤
      (2^20:ℝ)^Fintype.card I * β^(∑ i, width (k i)) / exp (log R/6)^(∑ i, active (k i)) := by
  have hp := b.pos
  have he := sum_charge h b
  rw [inv_pow, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at he
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact he

end

end NearTransversals.Reveal
