module

public import PositivePermanents.Higher.Orders
public import ArrayPermanents.Extrema.Tail

@[expose] public section

/-! Summing the endpoint estimate for a single direction. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Bundles ArrayPermanents.Multi ArrayPermanents.Layers
open ArrayPermanents.Tagged ArrayPermanents.Profiles ArrayPermanents.Charges
open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real
open SteinerMatchings.Budget (amount damp)

namespace Higher

variable {d n k j l N : ℕ} {w : Weights d n} {u : Bundle d n} {β H Z a t α : ℝ}

theorem ordered (b : Tails.Setting d H a t) (hα : 0 < α) (ha : α ≤ a)
    (h : Data w u) (ht : loss w u ≤ t) (hj : j ≤ n) :
    ‖orderTerm w u n ⌊α*n⌋₊ j‖ ≤ constant d H * Envelope.rate n (loss w u) * (1/2)^j := by
  have hc := one_le_constant d H
  have hr := Envelope.rate_pos n (loss w u)
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · rw [Profiles.weight_eq h,pow_zero,mul_one]
    refine (Extrema.small_weight h.frame le_rfl).trans
      (le_trans ?_ (le_mul_of_one_le_left hr.le hc))
    rw [← neg_mul]
    exact le_add_of_nonneg_right (by positivity)
  by_cases he : j ≤ d * ⌊α*n⌋₊
  · exact positive_order b (b.valid hα ha h ht hj' he).1 hj _
  have hx : d * ⌊α*n⌋₊ < j+d*(n-n) := by simpa using lt_of_not_ge he
  rw [order_zero h hx,norm_zero]
  positivity

theorem series (b : Tails.Setting d H a t) (hα : 0 < α) (ha : α ≤ a)
    (h : Data w u) (ht : loss w u ≤ t) :
    ‖sector w n ⌊α*n⌋₊ u‖ ≤ 2*constant d H * Envelope.rate n (loss w u) := by
  rw [sector_sum h le_rfl,mul_assoc,mul_comm (2:ℝ)]
  apply Tails.geometric (n+1) Subset.rfl (mul_nonneg
    (zero_le_one.trans (one_le_constant _ _)) (Envelope.rate_pos _ _).le)
  exact fun j hj => ordered b hα ha h ht (Nat.le_of_lt_succ (mem_range.mp hj))

end Higher

end

end PositivePermanents
