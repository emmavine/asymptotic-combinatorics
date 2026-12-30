module

public import SteinerMaxima.Prices.Data
public import SteinerMaxima.Shift.Total

@[expose] public section

/-! The free and anchored inequalities for one application of the recurrence. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift

namespace Prices

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {τ T A : ℝ} {Y : Rows n}
  {H S : Site n} {L : ℕ}

abbrev Valid (T A : ℝ) (t : Table n) (L : ℕ) (F : Field n) : Prop :=
  Bound boost (radius n T) A (factor t) L F

lemma Control.free (hc : Control u t τ) (h : Budget n T)
    (ha : 0 ≤ A) (hf : ∀ a, Fresh u (Y a)) (hy : ∀ a, Valid T A t L (Y a))
    (hL : H.card+4 ≤ L) (hT : (H.card:ℝ) + n*τ ≤ T) :
    weight boost H ∅ * ‖freeRow u t Y H ∅‖ ≤ decay * room T * A := by
  let price := freePrice boost (radius n T) ceiling u H
  have hw := weight_nonneg boost_pos.le H ∅
  have hp := hc.rows.free_price h.order boost_ge h.radius_pos.le ceiling_pos.le u H
  have hc' : (∑ x, ∑ y, ∑ a, ‖t x y a‖ * price x y a) ≤ decay * room T :=
    hp.trans (h.free (sum_nonneg fun x _ => loss_nonneg _ _ _) (hc.loss_sum H hT))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc' ha)
  unfold freeRow
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw) ?_
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro x _
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw) ?_
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro y _
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw) ?_
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro a _
  rw [norm_mul,mul_left_comm,mul_assoc (‖t x y a‖)]
  exact mul_le_mul_of_nonneg_left
    ((hy a).free boost_ge h.radius_pos.le ha ceiling_pos.le (factor_le hc.rows h.order)
      hc.bounded (hf a) hL x y a) (norm_nonneg _)

lemma Control.pin (hc : Control u t τ) (h : Budget n T)
    (ha : 0 ≤ A) (hf : ∀ a, Fresh u (Y a)) (hy : ∀ a, Valid T A t L (Y a))
    (hL : H.card+S.card+3 ≤ L) (hT : (H.card:ℝ) + n*τ ≤ T)
    (hS : 1 + (S.card:ℝ) ≤ T) (x : Fin n) :
    2 * boost * (weight boost H S * ‖pinRow u t Y H S x‖) ≤
      decay * (radius n T * factor t x) * A := by
  let price := pinPrice boost (radius n T) ceiling (factor t) u H S
  have hw := weight_nonneg boost_pos.le H S
  have hp := hc.rows.pin_price h.order boost_ge h.radius_pos.le ceiling_pos.le u H S x
    (hc.factor_sum h.order x)
  have hc' : 8 * boost * (∑ y, ∑ a, ‖t x y a‖ * price y a) ≤
      decay * (radius n T * factor t x) :=
    (mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num) boost_pos.le)).trans
      (h.pin (hc.loss_sum H hT) hS (factor_ge t x))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc' ha)
  rw [show (8:ℝ)*boost = (2*boost)*4 by ring, mul_assoc (2*boost),mul_assoc (2*boost)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) boost_pos.le)
  unfold pinRow
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw) ?_
  rw [mul_sum,mul_sum,sum_mul]
  apply sum_le_sum
  intro y _
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw) ?_
  rw [mul_sum,mul_sum,sum_mul]
  apply sum_le_sum
  intro a _
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  have hl : (len a:ℝ) ≤ 4 := by exact_mod_cast len_le a
  have he := (hy a).pin boost_ge h.radius_pos.le ha ceiling_pos.le (factor_le hc.rows h.order)
    (fun z => (factor_pos t z).le) hc.bounded (hf a) hL y a
  convert mul_le_mul hl (mul_le_mul_of_nonneg_left he (norm_nonneg (t x y a)))
    (mul_nonneg (norm_nonneg _) (cost_nonneg boost_pos.le _ _ _)) (by norm_num) using 1
    <;> simp only [price,cost] <;> ring

end Prices

end

end SteinerMaxima
