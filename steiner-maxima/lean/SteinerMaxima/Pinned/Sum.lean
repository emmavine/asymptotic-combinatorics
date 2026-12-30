module

public import SteinerMaxima.Pinned.Word

@[expose] public section

/-! Uniform bound on the anchored sum at a fixed order. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed

namespace Pinned

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R : ℝ} {H S : Site n}
  {l : List (Fin n)} {x y z p q : Fin n} {a : Tail n}

lemma fee_sum (hm : Mass t) (ht : Sym4 (four t)) (hf : FourBound t)
    (u : Phase n) (H S : Site n) (x p q : Fin n)
    (hc : 0 ≤ C) (he : 0 ≤ E) (hr : 0 ≤ R) :
    4000 * (∑ y, ∑ a, ‖t x y a‖ * fee u t C E R H S p q y a) ≤
      10^16 * ((1+S.card+(∑ i, loss u H i)) * E / n + R + C/(n:ℝ)^2) := by
  have ha := hm.collision x S
  have hb := loss_sum hm ht u H x
  have h₀ := hm.total (Nat.zero_lt_of_lt x.isLt) x
  have h₂ := onlyTwo_sum hm x p q
  have h₄ := onlyFour_sum ht hf x p q
  have h₁ : 0 ≤ ∑ i, loss u H i := sum_nonneg fun i _ => loss_nonneg _ _ _
  have fe (y : Fin n) (a : Tail n) :
      ‖t x y a‖ * fee u t C E R H S p q y a =
        E * (‖t x y a‖ * losses u H (y::suffix a) + ‖t x y a‖ * bad S y a) +
        R * ‖t x y a‖ + C * (‖t x y a‖ * onlyTwo t p q y a) +
        C * (‖t x y a‖ * onlyFour p q y a) := by
    unfold fee
    ring
  simp only [fe, sum_add_distrib, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hb ha) he)
    (mul_le_mul_of_nonneg_left h₀ hr))
    (mul_le_mul_of_nonneg_left h₂ hc)) (mul_le_mul_of_nonneg_left h₄ hc))
      (by norm_num : (0:ℝ) ≤ 4000)).trans ?_
  simp only [div_eq_mul_inv]
  linarith only [hr, show 0 ≤ E * (n:ℝ)⁻¹ by positivity,
    show 0 ≤ (S.card:ℝ) * E * (n:ℝ)⁻¹ by positivity,
    show 0 ≤ (∑ i, loss u H i) * E * (n:ℝ)⁻¹ by positivity,
    show 0 ≤ C * ((n:ℝ)^2)⁻¹ by positivity]

lemma anchor_estimate (h : Small u F L C E) (g : ∀ I : Site n, I.card ≤ L → ‖G I ∅‖ ≤ C)
    (r : Resolved t F G L R) (ht : Centered u t) (hm : Mass t) (hf : FourBound t)
    (hd : p ≠ q) (hp : p ∈ S) (hq : q ∈ S) (hs : Disjoint S H)
    (hl : H.card + S.card + 3 ≤ L) (x : Fin n) :
    ‖pinRow u t (fun _ => F) H S x -
      (if S = {p,q} then 6 * three t x p q * F (S ∪ H) ∅ else 0)‖ ≤
      10^16 * ((1+S.card+(∑ i, loss u H i)) * E / n + R + C/(n:ℝ)^2) := by
  refine le_trans ?_ (fee_sum hm ht.sym4 hf u H S x p q h.nonneg h.pos r.rn)
  rw [← capture_sum ht.sym3 F H S x p q hd, pinRow, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← mul_sub, norm_mul, norm_mul, Complex.norm_natCast]
  have hw := word h g r ht.sym3 hd hp hq hs hl y a
  have ha : (len a:ℝ) ≤ 4 := by exact_mod_cast len_le a
  refine (mul_le_mul (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) hw (norm_nonneg _)
    (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Pinned

end

end SteinerMaxima
