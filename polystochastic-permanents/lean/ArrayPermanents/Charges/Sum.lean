module

public import ArrayPermanents.Charges.Choices

@[expose] public section

/-! One bound for all orders and for every number of unused letters. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Layers Tagged Profiles
open NearTransversals (SmallScale)
open SteinerMatchings.Budget (ratio amount damp)

namespace Charges

variable {d n k j l N : ℕ} {w : Weights d n} {u : Bundle d n} {β H : ℝ}

def orderCost (d : ℕ) := max 1 (((Fintype.card (Mask d):ℝ)+1) * rowCost d)

theorem one_le_cost (d : ℕ) : 1 ≤ orderCost d := le_max_left _ _

theorem Valid.sum (g : Valid w u (j+d*(n-k)) β H) (hk : k ≤ n) (l : ℕ) :
    H^j * ‖orderTerm w u k l j‖ ≤
      orderCost d ^ (j+d*(n-k)) * β^(d*(n-k)) * damp d n (loss w u) := by
  rw [order_sum]
  have hb := g.moment.pos
  have hh := Budget.damp_pos d n (loss w u)
  have hc := rowCost_pos g.data.dim
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg
    (zero_le_one.trans g.ready.one) _)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (s := univ) (fun c _ => g.single hk c l)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hh.le
  simp only [Profiles.Choice,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have he : (Fintype.card (Mask d):ℝ)^j ≤
      ((Fintype.card (Mask d):ℝ)+1)^(j+d*(n-k)) :=
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) j).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (Nat.le_add_right _ _))
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) _

end Charges

end

end ArrayPermanents
