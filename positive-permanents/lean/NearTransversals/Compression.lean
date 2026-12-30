module

public import NearTransversals.Multiplicity

@[expose] public section

/-! Compressing the amplitude defect at a cost paid by the stationary value. -/

namespace NearTransversals.Reveal

open Finset Words Real
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

def compress (β R τ : ℝ) (D : L → ℝ) (x : L) := D x / (1 + R*τ/β)

structure Reserve (n N : ℕ) (β R τ : ℝ) : Prop where
  scale : SmallScale n N β
  one : 1 ≤ R
  rle : R ≤ N
  small : R*β ≤ 1/48
  pos : 0 ≤ τ
  pair : R^2*(2*τ) ≤ 1

structure Defect (n : ℕ) (τ : ℝ) (D : L → ℝ) : Prop where
  alphabet : Fintype.card L ≤ 3*n
  nonneg : ∀ x, 0 ≤ D x
  bounded : ∀ x, D x ≤ 3
  total : ∑ x, D x ≤ 24*n*τ

variable {n N : ℕ} {β R τ : ℝ} {D : L → ℝ}

theorem Reserve.rpos (h : Reserve n N β R τ) : 0 < R := zero_lt_one.trans_le h.one

theorem Reserve.ratio (h : Reserve n N β R τ) : 0 ≤ R*τ/β :=
  div_nonneg (mul_nonneg h.rpos.le h.pos) h.scale.pos.le

theorem Reserve.budget (h : Reserve n N β R τ) (hd : Defect n τ D) :
    Budget n N β R (compress β R τ D) where
  pos := h.scale.pos
  one := h.one
  small := h.small.trans (by norm_num)
  nonneg x := div_nonneg (hd.nonneg _) (add_nonneg zero_le_one h.ratio)
  bound x := (div_le_self (hd.nonneg x) (le_add_of_nonneg_right h.ratio)).trans (hd.bounded x)
  scale := h.scale
  rle := h.rle
  alphabet := hd.alphabet
  mean := by
    have hh := h.scale.pos
    simp only [compress, div_eq_mul_inv, ← sum_mul, ← mul_assoc R]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    rw [div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one h.ratio), mul_add, mul_one]
    have he : 24*(n:ℝ)*β * (R*τ/β) = R*(24*n*τ) := by field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_left hd.total h.rpos.le).trans (le_add_of_nonneg_left
      (by positivity))

theorem Reserve.letter (h : Reserve n N β R τ) (hd : Defect n τ D) (x : L) :
    β+D x ≤ exp (R*τ/β) * (β+compress β R τ D x) := by
  have hh := h.scale.pos
  have hp := add_pos_of_pos_of_nonneg zero_lt_one h.ratio
  have hu : 1 + R*τ/β ≤ exp (R*τ/β) := by rw [add_comm]; exact add_one_le_exp _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu ((h.budget hd).toCharge.weight _))
  rw [mul_add, compress, mul_div_cancel₀ _ hp.ne']
  exact add_le_add_left (le_mul_of_one_le_left hh.le (le_add_of_nonneg_right h.ratio)) _

theorem singles_le (d : L → ℕ) : (singles d).card ≤ Words.length d := by
  have hs : singles d ⊆ present d := fun x hx => mem_present.mpr (by rw [mem_singles.mp hx]; decide)
  exact (card_le_card hs).trans (present_le _)

theorem Reserve.pay (h : Reserve n (Fintype.card I) β R τ) (hd : Defect n τ D)
    {k : I → ℕ} {A : I → Finset L} (ha : Ordinary k A) :
    chargeProduct β D k A ≤ exp (3*R*β*n*τ) * chargeProduct β (compress β R τ D) k A := by
  have hh := h.scale.pos
  rw [charge_eq, charge_eq]
  refine (prod_le_prod₀ (fun x _ => add_nonneg hh.le (hd.nonneg x)) (fun x _ =>
    h.letter hd x)).trans ?_
  rw [prod_mul_distrib, prod_const, ← exp_nat_mul]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_)
    (prod_nonneg fun x _ => (h.budget hd).toCharge.weight _)
  have hc : ((singles (multiplicity k A)).card:ℝ) ≤ 3*Fintype.card I := by
    exact_mod_cast (singles_le _).trans ha.total
  refine (mul_le_mul_of_nonneg_right hc h.ratio).trans_eq ?_
  rw [← h.scale.square]
  field_simp

end

end NearTransversals.Reveal
