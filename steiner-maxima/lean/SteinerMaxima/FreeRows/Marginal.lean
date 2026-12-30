module

public import SteinerMaxima.FreeRows.Repeats
public import SteinerMaxima.Pinned.Mass

@[expose] public section

/-! Total loss in a symmetric collection of rows. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned

namespace FreeRows

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R P : ℝ} {H : Site n}
  {l : List (Fin n)} {x y z w : Fin n} {a : Tail n}

lemma first_eq (h₂ : Sym2 (two t)) (h₃ : Sym3 (three t)) (h₄ : Sym4 (four t))
    (f : Fin n → ℝ) :
    ∑ x, ∑ y, ∑ a, ‖t x y a‖ * f y = ∑ x, ∑ y, ∑ a, ‖t x y a‖ * f x := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun a _ => ?_
  have he : t y x a = t x y a := by
    rcases a with _|⟨z, _|w⟩
    · exact h₂ y x
    · exact congrFun (h₃.swap y x) z
    · exact congrFun (congrFun (h₄.swap y x) z) w
  rw [he]

lemma suffix_loss (h₃ : Sym3 (three t)) (h₄ : Sym4 (four t))
    (u : Phase n) (H : Site n) (x : Fin n) :
    ∑ y, ∑ a, ‖t x y a‖ * losses u H (y::suffix a) ≤
      3 * ∑ y, ∑ a, ‖t x y a‖ * loss u H y := by
  let f := loss u H
  have ha :
      ∑ y, ∑ z, ‖three t x y z‖ * f z = ∑ y, ∑ z, ‖three t x y z‖ * f y := by
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by rw [h₃.tail x y z]
  have hb :
      ∑ y, ∑ z, ∑ w, ‖four t x y z w‖ * f z =
        ∑ y, ∑ z, ∑ w, ‖four t x y z w‖ * f y := by
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun w _ => by rw [(h₄.tail x).swap y z]
  have hc := last_eq h₄ x f
  have h₂ : 0 ≤ ∑ y, ‖t x y none‖ * f y :=
    sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (loss_nonneg u H y)
  have h₃' : 0 ≤ ∑ y, ∑ z, ‖three t x y z‖ * f y :=
    sum_nonneg fun y _ => sum_nonneg fun z _ => mul_nonneg (norm_nonneg _) (loss_nonneg u H y)
  simp only [f, losses, Fintype.sum_option, Fintype.sum_prod_type, suffix, three, four,
    Option.toList_some, Option.toList_none, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, mul_zero, sum_const_zero, zero_add, mul_add, sum_add_distrib]
    at ha hb hc h₂ h₃' ⊢
  linarith only [ha,hb,hc,h₂,h₃']

lemma aggregate (h₂ : Sym2 (two t)) (h₃ : Sym3 (three t)) (h₄ : Sym4 (four t))
    (h : ∀ x, ∑ y, ∑ a, ‖t x y a‖ ≤ C) (u : Phase n) (H : Site n) :
    ∑ x, ∑ y, ∑ a, ‖t x y a‖ * losses u H (row x y a) ≤
      4 * C * ∑ x, loss u H x := by
  have ha : ∑ x, ∑ y, ∑ a, ‖t x y a‖ * loss u H x ≤ C * ∑ x, loss u H x := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    simp only [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h x) (loss_nonneg _ _ _)
  have hb := sum_le_sum (s:=univ) (fun x _ => suffix_loss h₃ h₄ u H x)
  rw [← mul_sum, first_eq h₂ h₃ h₄] at hb
  simp only [row, losses_cons, mul_add, sum_add_distrib] at hb ⊢
  linarith only [ha,hb]

end FreeRows

end

end SteinerMaxima
