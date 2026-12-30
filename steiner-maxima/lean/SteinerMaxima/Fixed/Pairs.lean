module

public import SteinerMaxima.Fixed.Distinct

@[expose] public section

/-! Diagonal pairs and the simultaneous release of two required points. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations

namespace Fixed

variable {n : ℕ}
variable {u : Phase n} {F : Field n} {L : ℕ} {C E : ℝ} {H S : Site n}
  {l : List (Fin n)} {x y z : Fin n}

lemma D_D (u : Phase n) (x : Fin n) (F : Field n) (H S : Site n) :
    D u x (D u x F) H S = -(u x)^2 * F H S - 2 * u x * D u x F H S := by
  by_cases hx : x ∈ H <;> simp [D_apply, N_apply, hx] <;> ring

lemma Small.diagonal (h : Small u F L C E) (x : Fin n) (hl : H.card + 2 ≤ L) :
    ‖act (D u) [x,x] F H ∅ - (-(u x)^2 * F H ∅)‖ ≤ 8 * (Shift.loss u H x * C + E) := by
  have he := h.single (x:=x) (l:=[]) (H:=H) (by simp) (by simp; omega)
  simp only [act_cons, act_nil, mul_one, List.length_nil, pow_zero] at he
  rw [act_cons, act_cons, act_nil, mul_one, Module.End.mul_apply, D_D, sub_right_comm,
    sub_self, zero_sub, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h.phase x) (by norm_num : (0:ℝ) ≤ 2))
    he (norm_nonneg _) (by norm_num)).trans ?_
  exact le_of_eq (by ring)

lemma Small.complete (h : Small u F L C E) (hx : x ∉ H) (hy : y ∉ H)
    (hd : x ≠ y) (hl : H.card + 4 ≤ L) :
    ‖act (D u) [x,y] F H {x,y} - F (insert y (insert x H)) ∅‖ ≤ 8*E := by
  have hy' : y ∉ insert x H := by simp [hy, Ne.symm hd]
  have hx' : ({x,y} : Site n).erase x = {y} := by simp [hd, Ne.symm hd]
  have hy'' : ({x,y} : Site n).erase y = {x} := by ext a; simp; grind
  have he :
      act (D u) [x,y] F H {x,y} - F (insert y (insert x H)) ∅ =
        -u y * F (insert x H) {y} + -u x * F (insert y H) {x} + u x * u y * F H {x,y} := by
    simp only [act_cons, act_nil, mul_one, Module.End.mul_apply, D_apply, N_apply, if_neg hx,
      if_neg hy, if_neg hy', hx', hy'', erase_singleton]
    ring
  have ha := h.marked (insert x H) {y} (singleton_nonempty _) (by
    rw [card_singleton,card_insert_of_notMem hx]; omega)
  have hb := h.marked (insert y H) {x} (singleton_nonempty _) (by
    rw [card_singleton,card_insert_of_notMem hy]; omega)
  have hc := h.marked H {x,y} (insert_nonempty _ _) (by
    rw [card_pair hd]; omega)
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, norm_neg]
  refine (add_le_add (add_le_add
    (mul_le_mul (h.phase y) ha (norm_nonneg _) (by norm_num))
    (mul_le_mul (h.phase x) hb (norm_nonneg _) (by norm_num)))
    (mul_le_mul (mul_le_mul (h.phase x) (h.phase y) (norm_nonneg _) (by norm_num))
      hc (norm_nonneg _) (by norm_num))).trans ?_
  exact le_of_eq (by ring)

end Fixed

end

end SteinerMaxima
