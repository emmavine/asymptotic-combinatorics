module

public import NearTransversals.Rewarded

@[expose] public section

/-! No defect weights are needed for the constant axis. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]
    {β R : ℝ} {D : L → ℝ} {A : I → Finset L} {i : I}

def payCount (A : I → Finset L) (σ : Ranking I) := ∑ i, debit A σ i

theorem Charge.constant_local (h : Charge β R D) (σ : Ranking I) (A : I → Finset L) (i : I) :
    (if rewarded A σ i then R else 1) * (β⁻¹)^(2*debit A σ i) ≤
      localCost β R D (fun _ => 3) σ A i := by
  by_cases hd : (A i).card = 1
  · rw [if_pos (show rewarded A σ i from Or.inl hd),debit,if_pos hd,mul_add,mul_one,
      Reveal.old,← visited_eq]
    exact h.repetition _ ((repeated_three _).mpr hd)
  rw [debit,if_neg hd,localCost]
  by_cases hc : rewarded A σ i
  · rw [if_pos hc]
    obtain ⟨h3,he⟩ := hc.resolve_left hd
    rw [copied_old he,h3]
    have hu := (h.cost_parts 3 (history A σ i) (A i)).2.2.1
    rw [flag_pos (And.intro h3 (copied_history.mpr he)), one_mul] at hu
    exact hu
  rw [if_neg hc,one_mul,Reveal.old,← visited_eq]
  exact (h.old_only inter_subset_left inter_subset_right).trans (h.cost_parts _ _ _).1

theorem Charge.constant_product (h : Charge β R D) (σ : Ranking I) (A : I → Finset L) :
    R^(rewards A σ).card * (β⁻¹)^(2*payCount A σ) ≤
      ∏ i, localCost β R D (fun _ => 3) σ A i := by
  have hp := h.pos
  have hr := h.rpos
  have he := prod_le_prod₀ (s := univ) (fun i _ =>
    mul_nonneg (show (0:ℝ) ≤ if rewarded A σ i then R else 1 by split <;> positivity)
      (show 0 ≤ (β⁻¹)^(2*debit A σ i) by positivity)) (fun i _ => h.constant_local σ A i)
  rwa [prod_mul_distrib,← prod_filter,prod_const,prod_pow_eq_pow_sum,← mul_sum] at he

theorem payCount_le (A : I → Finset L) (σ : Ranking I) :
    payCount A σ ≤ 2 * Fintype.card I := by
  simpa only [payCount,sum_const,card_univ,smul_eq_mul,mul_comm] using
    sum_le_sum (s := univ) (fun i _ => debit_two A i σ)

end

end NearTransversals.Reveal
