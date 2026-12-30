module

public import NearTransversals.MeanGain
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Conditional factors for one row

The packet sums the costs of keeping zero, one or two constraints.
Two-position marginals suffice to integrate it.
-/

namespace NearTransversals.Reveal

open Finset
open scoped Classical

noncomputable section

variable {L : Type*} [DecidableEq L]

def packet (P : L → ℝ) (A : Finset L) : ℝ :=
  1 + (∑ x ∈ A, P x) + ∑ x ∈ A, ∑ y ∈ A.erase x, P x * P y

variable {P : L → ℝ} {A B : Finset L} {x y : L}

theorem packet_one (h : ∀ i, 0 ≤ P i) (A : Finset L) : 1 ≤ packet P A := by
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => h _)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (h _) (h _)))

theorem packet_nonneg (h : ∀ i, 0 ≤ P i) (A : Finset L) : 0 ≤ packet P A :=
  zero_le_one.trans (packet_one h A)

theorem packet_single (h : ∀ i, 0 ≤ P i) (hx : x ∈ A) : P x ≤ packet P A := by
  refine (single_le_sum (f := P) (fun _ _ => h _) hx).trans ?_
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (h _) (h _)))

theorem packet_pair (h : ∀ i, 0 ≤ P i) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    P x * P y ≤ packet P A := by
  have hh (i : L) : 0 ≤ ∑ j ∈ A.erase i, P i*P j :=
    sum_nonneg fun _ _ => mul_nonneg (h _) (h _)
  have he : P x * P y ≤ ∑ j ∈ A.erase x, P x * P j :=
    single_le_sum (f := fun j => P x*P j) (fun _ _ => mul_nonneg (h x) (h _))
      (mem_erase.mpr ⟨hne.symm,hy⟩)
  refine he.trans ((single_le_sum (f := fun i => ∑ j ∈ A.erase i, P i*P j)
    (fun i _ => hh i) hx).trans ?_)
  exact le_add_of_nonneg_left (add_nonneg zero_le_one (sum_nonneg (fun _ _ => h _)))

theorem packet_prod (h : ∀ i, 0 ≤ P i) (hs : B ⊆ A) (hb : B.card ≤ 2) :
    ∏ x ∈ B, P x ≤ packet P A := by
  rcases (show B.card = 0 ∨ B.card = 1 ∨ B.card = 2 by omega) with hz | ho | ht
  · rw [card_eq_zero.mp hz, prod_empty]; exact packet_one h _
  · obtain ⟨x,rfl⟩ := card_eq_one.mp ho
    rw [prod_singleton]
    exact packet_single h (hs (mem_singleton_self _))
  obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp ht
  rw [prod_pair hne]
  exact packet_pair h (hs (by simp)) (hs (by simp)) hne

structure Charge (β R : ℝ) (D : L → ℝ) : Prop where
  pos : 0 < β
  one : 1 ≤ R
  small : R*β ≤ 1
  nonneg : ∀ i, 0 ≤ D i
  bound : ∀ i, D i ≤ 3

def cost (β R : ℝ) (D : L → ℝ) (E : Finset L) (x : L) :=
  β⁻¹*(β+R*D x) + flag (x ∈ E) * (β⁻¹)^2

variable {β R : ℝ} {D : L → ℝ} {E : Finset L}

theorem Charge.rpos (h : Charge β R D) : 0 < R := zero_lt_one.trans_le h.one

theorem Charge.unit (h : Charge β R D) : β ≤ 1 :=
  (le_mul_of_one_le_left h.pos.le h.one).trans h.small

theorem Charge.weight (h : Charge β R D) (x : L) : 0 ≤ β+D x :=
  add_nonneg h.pos.le (h.nonneg _)

theorem Charge.weight_le (h : Charge β R D) (x : L) : β+D x ≤ 4 := by
  linarith [h.unit, h.bound x]

theorem Charge.base (h : Charge β R D) (E : Finset L) (x : L) :
    β⁻¹ * (β+R*D x) ≤ cost β R D E x :=
  le_add_of_nonneg_right (mul_nonneg (flag_nonneg _) (sq_nonneg _))

theorem Charge.fresh (h : Charge β R D) (E : Finset L) (x : L) :
    β⁻¹ * (β+D x) ≤ cost β R D E x := by
  exact (mul_le_mul_of_nonneg_left (add_le_add_right
    (le_mul_of_one_le_left (h.nonneg x) h.one) _) (inv_nonneg.mpr h.pos.le)).trans (h.base E x)

theorem Charge.pos_cost (h : Charge β R D) (E : Finset L) (x : L) :
    0 ≤ cost β R D E x :=
  (mul_nonneg (inv_nonneg.mpr h.pos.le) (h.weight _)).trans (h.fresh E x)

theorem Charge.old (h : Charge β R D) (hx : x ∈ E) : (β⁻¹)^2 ≤ cost β R D E x := by
  have hp := h.pos
  have hr := h.rpos
  have hd := h.nonneg x
  rw [cost, flag_pos hx, one_mul]
  exact le_add_of_nonneg_left (by positivity)

theorem Charge.two (h : Charge β R D) (x y : L) :
    R*(β+D x)*(β+D y) ≤ 5*((β+R*D x)+(β+R*D y)) := by
  have hp := h.pos
  have hr := h.rpos
  have hx := h.nonneg x
  have hy := h.nonneg y
  linarith [mul_le_mul_of_nonneg_right h.small hp.le,
    mul_le_mul_of_nonneg_right h.unit (mul_nonneg hr.le hx),
    mul_le_mul_of_nonneg_right h.unit (mul_nonneg hr.le hy),
    mul_le_mul_of_nonneg_right (h.bound x) (mul_nonneg hr.le hy),
    mul_nonneg hr.le hx, mul_nonneg hr.le hy]

end

end NearTransversals.Reveal
