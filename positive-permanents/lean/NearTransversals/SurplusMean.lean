module

public import NearTransversals.ParityPayment
public import NearTransversals.Surplus

@[expose] public section

/-! Integrating the rounded estimate, first over orders and then over the rows. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    {β : ℝ} {D : L → ℝ} {A : I → Finset L} {s : Savings} {n : ℕ}

def totalCost (s : Savings) (β : ℝ) (N : ℕ) :=
  144 * (N:ℝ) * (s.overhead * (β^2)^(N+1))

theorem totalCost_nonneg (s : Savings) (β : ℝ) (N : ℕ) : 0 ≤ totalCost s β N := by
  have hh := s.overhead_pos
  unfold totalCost
  positivity

theorem surplus_row (ha : ThreeRows A)
    (b : Budget n (Fintype.card I) β (s.rate (Fintype.card I)) D) (σ : Ranking I) :
    surplus A σ * (s.B^Fintype.card I * (β^2)^rounded A) ≤
      totalCost s β (Fintype.card I) *
        ∏ i, localCost β (s.rate (Fintype.card I)) D (fun _ => 3) σ A i := by
  have hu := b.toCharge.constant_product σ A
  have hb := s.pos
  have hr := b.rpos
  have hp := b.pos
  by_cases hh : 0 < surplus A σ
  · have he := s.positive_payment hp b.small (rewards_bound (Ordinary.short ha) σ)
      (surplus_pos hh)
    have ht := he.trans (mul_le_mul_of_nonneg_left hu
      (mul_nonneg s.overhead_pos.le (by positivity)))
    rw [totalCost,mul_assoc (144 * _)]
    exact mul_le_mul (surplus_le ha b.scale.size σ) ht (by positivity) (by positivity)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) (by positivity)).trans
      (mul_nonneg (totalCost_nonneg _ _ _) (le_trans (by positivity) hu))

theorem surplus_average (ha : ThreeRows A)
    (b : Budget n (Fintype.card I) β (s.rate (Fintype.card I)) D) :
    s.B^Fintype.card I * (β^2)^rounded A ≤
      totalCost s β (Fintype.card I) *
        (𝔼 σ : Ranking I, ∏ i, localCost β (s.rate (Fintype.card I)) D (fun _ => 3) σ A i) := by
  have hh := mean_ge (fun σ => surplus_row ha b σ)
  rw [← expect_mul,← mul_expect] at hh
  have hb := s.pos
  exact (le_mul_of_one_le_left (by positivity) (surplus_mean ha)).trans hh

theorem rounded_estimate {μ : I → Finset L → ℝ}
    (h : ∀ i, Law n (s.rate (Fintype.card I)) 3 (μ i))
    (b : Budget n (Fintype.card I) β (s.rate (Fintype.card I)) D) :
    (∑ A, mass μ A * (β^2)^rounded A) ≤
      totalCost s β (Fintype.card I) * 65536^Fintype.card I / s.B^Fintype.card I := by
  rw [le_div_iff₀ (pow_pos s.pos _),mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (average_process_bound (k := fun _ => 3) h b)
    (totalCost_nonneg _ _ _))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun A _ => ?_
  rw [mul_left_comm _ (mass μ A),mul_left_comm (totalCost _ _ _) (mass μ A)]
  by_cases hm : mass μ A = 0
  · simp [hm]
  exact mul_le_mul_of_nonneg_left (surplus_average
    (ordinary_of_mass (k := fun _ => 3) h hm) b) (mass_pos (k := fun _ => 3) h _)

end

end NearTransversals.Reveal
