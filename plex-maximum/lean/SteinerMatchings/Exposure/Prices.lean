module

public import SteinerMatchings.Exposure.Score

@[expose] public section

/-! Deterministic estimates for a product of letter costs. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal Real

namespace Exposure

variable {n : ℕ} {β R : ℝ} {D : Fin n → ℝ} {E O T B : Finset (Fin n)}

theorem one_cost (h : Charge β R D) (E : Finset (Fin n)) (x : Fin n) :
    1 ≤ cost β R D E x := by
  refine le_trans ?_ (h.fresh E x)
  rw [← div_eq_inv_mul,le_div_iff₀ h.pos,one_mul]
  exact le_add_of_nonneg_right (h.nonneg _)

theorem enlarge (h : Charge β R D) (E : Finset (Fin n)) (hs : B ⊆ T) :
    ∏ x ∈ B, cost β R D E x ≤ ∏ x ∈ T, cost β R D E x := by
  rw [← prod_sdiff hs]
  exact le_mul_of_one_le_left (prod_nonneg fun _ _ => h.pos_cost _ _)
    (by
      rw [← prod_const_one (s := T \ B)]
      exact prod_le_prod₀ (fun _ _ => zero_le_one) (fun x _ => one_cost h E x))

theorem pay (h : Charge β R D) (ho : O ⊆ T) (hb : B ⊆ T) (he : O ⊆ E)
    (hd : Disjoint O B) :
    (β⁻¹)^(2*O.card+B.card) * isolatedWeight β D B ≤ ∏ x ∈ T, cost β R D E x := by
  have hp := h.pos
  refine le_trans ?_ (enlarge h E (union_subset ho hb))
  rw [prod_union hd,pow_add,pow_mul,mul_assoc]
  apply mul_le_mul
  · rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ hx => h.old (he hx))
  · rw [isolatedWeight,← prod_const,← prod_mul_distrib]
    exact prod_le_prod₀ (fun x _ => mul_nonneg (inv_nonneg.mpr hp.le) (h.weight x))
      (fun x _ => h.fresh E x)
  · exact mul_nonneg (by positivity) (h.weight_nonneg _)
  · exact prod_nonneg fun _ _ => h.pos_cost _ _

/-- A bonus is needed only if no old letter has been read. When one
retains a defect, its coefficient already contains the bonus. -/
theorem extra_cost (h : Charge β R D) (E B : Finset (Fin n)) :
    R * ((β⁻¹)^B.card * isolatedWeight β D B) ≤ R + ∏ x ∈ B, cost β R D E x := by
  let f := fun x => β⁻¹ * (β+D x)
  have he (x : Fin n) : f x = 1 + β⁻¹ * D x := by
    simp [f,mul_add,inv_mul_cancel₀ h.pos.ne']
  have hp (x : Fin n) : 0 ≤ f x := mul_nonneg (inv_nonneg.mpr h.pos.le) (h.weight _)
  have hb (x : Fin n) : 1 + R * (β⁻¹ * D x) ≤ cost β R D E x := by
    refine le_trans ?_ (h.base E x)
    rw [mul_add,inv_mul_cancel₀ h.pos.ne',mul_left_comm R]
  rw [isolatedWeight,← prod_const,← prod_mul_distrib]
  change R * (∏ x ∈ B, f x) ≤ _
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x B hx ih =>
    have hu := prod_le_prod₀ (s := B) (fun y _ => hp y)
      (fun y _ => show f y ≤ cost β R D E y from h.fresh _ _)
    have ht := mul_le_mul_of_nonneg_left hu
      (mul_nonneg h.rpos.le (mul_nonneg (inv_nonneg.mpr h.pos.le) (h.nonneg x)))
    have hh := mul_le_mul_of_nonneg_right (hb x)
      (prod_nonneg (s := B) fun y _ => h.pos_cost E y)
    rw [prod_insert hx,prod_insert hx,he]
    linarith only [ih,ht,hh]

theorem omit_weight (h : Charge β R D) {d : ℕ} (ht : T.card ≤ d) (hb : B ⊆ T) :
    isolatedWeight β D T ≤ 4^d * isolatedWeight β D B := by
  unfold isolatedWeight
  rw [← prod_sdiff hb]
  refine mul_le_mul_of_nonneg_right ?_ (h.weight_nonneg _)
  refine le_trans ?_ (pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num)
    ((card_le_card (show T \ B ⊆ T from sdiff_subset)).trans ht))
  rw [← prod_const]
  exact prod_le_prod₀ (fun x _ => h.weight x) (fun x _ => h.weight_le x)

end Exposure

end

end SteinerMatchings
