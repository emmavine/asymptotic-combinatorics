module

public import SteinerMaxima.FreeRows.Sum

@[expose] public section

/-! The diagonal and double-triple contributions to the fixed-order recurrence. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned

namespace FreeRows

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R P : ℝ} {H : Site n}
  {l : List (Fin n)} {x y z w : Fin n} {a : Tail n}

def correction (u : Phase n) (t : Table n) : ℂ :=
  ∑ x, -(two t x x * (u x)^2)

def cubic (u : Phase n) (t : Table n) (G : Field n) (H : Site n) : ℂ :=
  ∑ x, ∑ y, ∑ z, (three t x y z)^2 * (u x * u y * u z) *
    G (insert x (insert y (insert z H))) ∅

lemma principal_eq (u : Phase n) (t : Table n) (F G : Field n) (H : Site n) :
    ∑ x, ∑ y, ∑ a, t x y a * main u t F G H x y a =
      correction u t * F H ∅ - 6 * cubic u t G H := by
  have he (x y : Fin n) :
      ∑ a, t x y a * main u t F G H x y a =
        (if x = y then -(two t x x * (u x)^2) * F H ∅ else 0) -
        6 * ∑ z, (three t x y z)^2 * (u x * u y * u z) *
          G (insert x (insert y (insert z H))) ∅ := by
    rw [tail_expand, mul_sum]
    simp only [main, mul_zero, sum_const_zero, add_zero, U, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [sub_eq_add_neg, ← sum_neg_distrib]
    apply congrArg₂ (· + ·)
    · by_cases h : x = y
      · subst y; simp [two]; ring
      rw [if_neg h, if_neg h, mul_zero]
    · refine sum_congr rfl fun z _ => ?_
      unfold three
      ring
  simp only [he, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum,
    correction, cubic, ← sum_mul]

lemma estimate (h : Small u F L C (C/n)) (ht : Centered u t) (hm : Mass t)
    (hf : Piled t) (g : ∀ I : Site n, I.card ≤ L → ‖G I ∅‖ ≤ C)
    (r : Resolved t F G L (P/(n:ℝ)^2)) (hp : 0 ≤ P) (hn : 0 < n) (hl : H.card+4 ≤ L) :
    ‖freeRow u t (fun _ => F) H ∅ - (correction u t * F H ∅ - 6 * cubic u t G H)‖ ≤
      totalError C P (∑ i, loss u H i) (∑ x, rho t x) n := by
  rw [← principal_eq, freeRow, ← sum_sub_distrib]
  refine le_trans ?_ (total_bill ht hm hf hn H h.nonneg hp)
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (approx h hm g r hl x y a) (norm_nonneg _)

theorem step {T τ : ℝ} {j A : ℕ} (ht : Centered u t) (hm : Control u t τ)
    (hf : FourBound t) (hp : Piled t) (h : Budget n T)
    (hT : (A:ℝ)+n*τ ≤ T) (hL : H.card+4*(j+1) ≤ A) :
    ‖((j:ℂ)+1) * Y u t (j+1) H ∅ -
      (correction u t * Y u t j H ∅ - 6 * cubic u t (prev u t j) H)‖ ≤
      totalError (amount A T) (price (amount A T) T j) (∑ i, loss u H i) (∑ x, rho t x) n := by
  rw [Y_free ht]
  have hl : H.card+4+4*j ≤ A := by omega
  exact estimate (small ht hm h hT hl) ht hm.rows hp (prev_small ht hm h hT hl)
    (resolve ht hm hf h hT hl) (price_nonneg (amount_nonneg A h.nonneg) h.nonneg j)
      h.order le_rfl

end FreeRows

end

end SteinerMaxima
