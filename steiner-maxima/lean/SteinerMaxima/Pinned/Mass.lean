module

public import SteinerMaxima.Pinned.Basic
public import SteinerMaxima.Fixed.Small

@[expose] public section

/-! Mass of two prescribed positions and of the coordinate losses. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed

namespace Pinned

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R : ℝ} {H S : Site n}
  {l : List (Fin n)} {x y z p q : Fin n} {a : Tail n}

lemma hitSum (hs : Sym4 (four t)) (hf : FourBound t) (x p q : Fin n) :
    ∑ y, ∑ z, ∑ w, ‖four t x y z w‖ * (pairAt p q y z + pairAt p q y w + pairAt p q z w)
      ≤ 3 * (100000 / (n:ℝ)^2) := by
  have ha := hf x p q
  have hb : ∑ z, ‖four t x p z q‖ ≤ 100000 / (n:ℝ)^2 := by
    refine le_trans (le_of_eq ?_) ha
    exact sum_congr rfl fun z _ => by rw [(hs.tail x).tail p z q]
  have hc : ∑ y, ‖four t x y p q‖ ≤ 100000 / (n:ℝ)^2 := by
    refine le_trans (le_of_eq ?_) hb
    exact sum_congr rfl fun y _ => by rw [(hs.tail x).swap y p]
  simp only [mul_add, sum_add_distrib, pairAt, mul_ite, mul_one, mul_zero,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
  linarith

lemma onlyFour_sum (hs : Sym4 (four t)) (hf : FourBound t) (x p q : Fin n) :
    ∑ y, ∑ a, ‖t x y a‖ * onlyFour p q y a ≤ 600000 / (n:ℝ)^2 := by
  have he (y z w : Fin n) :
      doubleAt p q y z w = (pairAt p q y z + pairAt p q y w + pairAt p q z w) +
        (pairAt q p y z + pairAt q p y w + pairAt q p z w) := by unfold doubleAt; ring
  calc
    _ = ∑ y, ∑ z, ∑ w, ‖four t x y z w‖ * doubleAt p q y z w := by
      simp [Fintype.sum_option, Fintype.sum_prod_type, four, onlyFour]
    _ ≤ _ := by
      have ha := hitSum hs hf x p q
      have hb := hitSum hs hf x q p
      simp only [he, mul_add, sum_add_distrib] at ha hb ⊢
      exact (add_le_add ha hb).trans (le_of_eq (by ring))

lemma last_eq (hs : Sym4 (four t)) (x : Fin n) (f : Fin n → ℝ) :
    ∑ y, ∑ z, ∑ w, ‖four t x y z w‖ * f w =
      ∑ y, ∑ z, ∑ w, ‖four t x y z w‖ * f y := by
  calc
    _ = ∑ y, ∑ z, ∑ w, ‖four t x y z w‖ * f z := by
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by
        rw [(hs.tail x).tail y w z]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
        sum_congr rfl fun w _ => by rw [(hs.tail x).swap z y]

lemma loss_sum (h : Mass t) (hs : Sym4 (four t)) (u : Phase n) (H : Site n) (x : Fin n) :
    ∑ y, ∑ a, ‖t x y a‖ * losses u H (y :: suffix a) ≤
      (300000 / (n:ℝ)) * ∑ y, loss u H y := by
  let f := loss u H
  have ha := h.linear x f (loss_nonneg u H)
  have hb := (h.second_eq x f).le.trans ha
  have hc : ∑ y, ∑ z, ∑ w, ‖four t x y z w‖ * f w ≤
      (100000 / (n:ℝ)) * ∑ y, f y := by
    rw [last_eq hs]
    refine le_trans ?_ ha
    refine sum_le_sum fun y _ => ?_
    simp only [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (loss_nonneg _ _ _)
    rw [pair_expand]
    have h₀ : 0 ≤ ∑ z, ‖three t x y z‖ := by positivity
    linarith [norm_nonneg (two t x y)]
  have he : 0 ≤ ∑ y, ‖t x y none‖ * loss u H y :=
    sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (loss_nonneg u H y)
  simp only [f, losses, Fintype.sum_option, Fintype.sum_prod_type, suffix, second, four,
    Option.toList_some, Option.toList_none, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, mul_zero, sum_const_zero, zero_add, mul_add, sum_add_distrib] at ha hb hc ⊢
  simp only [div_eq_mul_inv] at ha hb hc ⊢
  linarith only [ha,hb,hc,he]

end Pinned

end

end SteinerMaxima
