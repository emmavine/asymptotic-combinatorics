module

public import SteinerMaxima.Prices.Induction

@[expose] public section

/-! The cost of a free configuration, a nonempty mark set, and the geometric majorant. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift

namespace Prices

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {τ T A : ℝ} {Y : Rows n}
  {H S : Site n} {L : ℕ}

variable {f : ℕ → ℂ} {X : Readings n} {j b : ℕ}

lemma of_cost {F : Field n} (h : cost boost F H S ≤ A) : ‖F H S‖ ≤ 2^H.card * A := by
  rw [cost,weight,inv_pow,mul_assoc,inv_mul_le_iff₀ (by positivity)] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ boost_ge)).trans h

lemma Recurrence.term (hx : Recurrence u t f X) (hc : Control u t τ)
    (h : Budget n T) (ha : 0 ≤ A)
    (hT : ((H.card + S.card + 4*j:ℕ):ℝ) + n*τ ≤ T)
    (hf : ∀ i, b ≤ i → i ≤ b+4*j → ‖f i‖ ≤ A) :
    ‖X j b H S‖ ≤ 2^H.card * level T j A :=
  of_cost ((hx.majorize hc h ha j hT hf).plain _ _ (by omega) le_rfl)

lemma Recurrence.term_mark (hx : Recurrence u t f X) (hc : Control u t τ)
    (h : Budget n T) (ha : 0 ≤ A)
    (hT : ((H.card + S.card + 4*j:ℕ):ℝ) + n*τ ≤ T)
    (hf : ∀ i, b ≤ i → i ≤ b+4*j → ‖f i‖ ≤ A) (hs : S.Nonempty) :
    ‖X j b H S‖ ≤ 2^H.card * (radius n T * ceiling * level T j A) :=
  of_cost (((hx.majorize hc h ha j hT hf).any h.radius_pos.le (level_nonneg h.nonneg ha j)
    (factor_le hc.rows h.order)) _ _ (card_pos.mpr hs) le_rfl)

lemma level_exp (ht : 0 ≤ T) (ha : 0 ≤ A) (j : ℕ) :
    level T j A ≤ (decay * Real.exp 1)^j * Real.exp (room T) * A := by
  have hd := decay_pos
  refine mul_le_mul_of_nonneg_right ?_ ha
  refine (mul_le_mul_of_nonneg_left (stairs_exp (room_pos ht).le j)
    (pow_nonneg hd.le _)).trans ?_
  rw [Real.exp_add, mul_pow, ← Real.exp_nat_mul,mul_one]
  exact le_of_eq (by ring)

lemma level_fixed (ht : 0 ≤ T) (ha : 0 ≤ A) (j : ℕ) :
    level T j A ≤ Real.exp (room T) * A := by
  refine (level_exp ht ha j).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (Real.exp_pos _).le ?_) ha)
  have := decay_pos
  exact pow_le_one₀ (by positivity) (by unfold decay; linarith only [Real.exp_one_lt_d9])

end Prices

end

end SteinerMaxima
