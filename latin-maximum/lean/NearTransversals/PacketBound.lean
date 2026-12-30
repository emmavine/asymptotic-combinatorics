module

public import NearTransversals.Packet

@[expose] public section

/-! Payment of the old and singleton constraints on one row. -/

namespace NearTransversals.Reveal

open Finset
open scoped Classical

noncomputable section

variable {L : Type*} [DecidableEq L] {A E O S : Finset L}
    {β R : ℝ} {D : L → ℝ}

def isolatedWeight (β : ℝ) (D : L → ℝ) (S : Finset L) := ∏ x ∈ S, (β+D x)

theorem Charge.weight_nonneg (h : Charge β R D) (S : Finset L) :
    0 ≤ isolatedWeight β D S := prod_nonneg fun _ _ => h.weight _

theorem Charge.short (h : Charge β R D) (ho : O ⊆ A) (hs : S ⊆ A)
    (he : O ⊆ E) (hd : Disjoint O S) (hc : O.card + S.card ≤ 2) :
    (β⁻¹)^(2*O.card+S.card) * isolatedWeight β D S ≤ packet (cost β R D E) A := by
  have hp := h.pos
  have hu : (O ∪ S).card ≤ 2 := (card_union_le _ _).trans hc
  refine le_trans ?_ (packet_prod (h.pos_cost E) (union_subset ho hs) hu)
  rw [prod_union hd, pow_add, pow_mul, mul_assoc]
  apply mul_le_mul
  · rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ hx => h.old (he hx))
  · rw [isolatedWeight, ← prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun x _ => mul_nonneg (inv_nonneg.mpr hp.le) (h.weight x))
      (fun x _ => h.fresh E x)
  · exact mul_nonneg (by positivity) (h.weight_nonneg _)
  · exact prod_nonneg fun _ _ => h.pos_cost _ _

theorem Charge.old_only (h : Charge β R D) (ho : O ⊆ A) (he : O ⊆ E) :
    (β⁻¹)^(2*min O.card 2) ≤ packet (cost β R D E) A := by
  obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (s := O) (min_le_left O.card 2)
  rw [← hc, pow_mul, ← prod_const]
  exact (prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ hx => h.old (he (hb hx)))).trans
    (packet_prod (h.pos_cost E) (hb.trans ho) (hc.le.trans (min_le_right _ _)))

theorem Charge.payment (h : Charge β R D) (ho : O ⊆ A) (hs : S ⊆ A)
    (he : O ⊆ E) (hd : Disjoint O S) (hc : O.card + S.card ≤ 3) :
    (β⁻¹)^credit O.card S.card * isolatedWeight β D S ≤ 4 * packet (cost β R D E) A := by
  have hp := h.pos
  have hh : packet (cost β R D E) A ≤ 4 * packet (cost β R D E) A :=
    le_mul_of_one_le_left (packet_nonneg (h.pos_cost _) _) (by norm_num)
  by_cases hu : O.card + S.card ≤ 2
  · rw [credit_short hu]
    exact (h.short ho hs he hd hu).trans hh
  by_cases hz : S = ∅
  · subst S
    simpa [credit,isolatedWeight] using (h.old_only ho he).trans hh
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hz
  have hs' := card_erase_of_mem hx
  have hx' := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  have heq : credit O.card S.card = 2*O.card+(S.erase x).card := by unfold credit; omega
  have hi := h.short ho ((erase_subset x S).trans hs) he (hd.mono_right (erase_subset _ _))
    (by omega)
  rw [heq, isolatedWeight, ← mul_prod_erase _ _ hx, mul_left_comm]
  exact mul_le_mul (h.weight_le x) hi (mul_nonneg (by positivity) (h.weight_nonneg _))
    (by norm_num)

theorem Charge.pair_empty (h : Charge β R D) (hs : S ⊆ A) (hc : S.card ≤ 2) :
    R * ((β⁻¹)^S.card * isolatedWeight β D S) ≤ packet (cost β R D E) A + R := by
  have hr := h.rpos
  have hp := h.pos
  have hu (x : L) : 0 ≤ β+R*D x := add_nonneg hp.le (mul_nonneg hr.le (h.nonneg _))
  refine le_trans ?_ (add_le_add_left (packet_prod (h.pos_cost E) hs hc) R)
  have he : ∏ x ∈ S, β⁻¹ * (β+R*D x) ≤ ∏ x ∈ S, cost β R D E x :=
    prod_le_prod₀ (fun x _ => mul_nonneg (by positivity) (hu x)) (fun _ _ => h.base _ _)
  refine le_trans ?_ (add_le_add_left he R)
  rw [prod_mul_distrib, prod_const]
  have hb : R * isolatedWeight β D S ≤ (∏ x ∈ S, (β+R*D x)) + R*β^S.card := by
    rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with hz | ho | ht
    · rw [card_eq_zero.mp hz]
      simp [isolatedWeight]
    · obtain ⟨x,rfl⟩ := card_eq_one.mp ho
      simp only [isolatedWeight, prod_singleton, card_singleton, pow_one]
      linarith
    · obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp ht
      rw [isolatedWeight, prod_pair hne, prod_pair hne, ht]
      linarith [sq_nonneg β, mul_nonneg (sub_nonneg.mpr h.one)
        (mul_nonneg (mul_nonneg hr.le (h.nonneg x)) (h.nonneg y))]
  rw [mul_left_comm R]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (β⁻¹)^S.card)).trans_eq ?_
  rw [mul_add, mul_left_comm _ R, ← mul_pow, inv_mul_cancel₀ hp.ne', one_pow, mul_one]

theorem Charge.triple_singles (h : Charge β R D) (hs : S ⊆ A) (hc : S.card = 3) :
    R * ((β⁻¹)^2 * isolatedWeight β D S) ≤ 10 * packet (cost β R D E) A := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
  have hp := h.pos
  have hr := h.rpos
  have hz : z ∈ A := hs (by simp)
  have hu (i : L) (hi : i ∈ A) (hne : i ≠ z) :
      (β⁻¹)^2 * (β+R*D i) * (β+D z) ≤ packet (cost β R D E) A := by
    rw [show (β⁻¹)^2 * (β+R*D i) * (β+D z) = (β⁻¹*(β+R*D i))*(β⁻¹*(β+D z)) by ring]
    exact (mul_le_mul (h.base E i) (h.fresh E z) (mul_nonneg (by positivity) (h.weight _))
      (h.pos_cost _ _)).trans (packet_pair (h.pos_cost E) hi hz hne)
  rw [isolatedWeight, prod_insert (by simp [hxy,hxz]), prod_pair hyz]
  linarith only [hu x (hs (by simp)) hxz, hu y (hs (by simp)) hyz,
    mul_le_mul_of_nonneg_right (h.two x y) (mul_nonneg (sq_nonneg β⁻¹) (h.weight z))]

end

end NearTransversals.Reveal
