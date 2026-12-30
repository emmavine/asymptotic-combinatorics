module

public import SteinerMaxima.Tensor.Bracket

@[expose] public section

/-! The full line and the line through an anchor. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift

namespace Tensor

variable {n : ℕ}
variable {R : Type*} [Ring R] [Algebra ℂ R] {u : Phase n}

def line (t : Table n) (X : Fin n → R) : R :=
  T2 (two t) X + T3 (three t) X + T4 (four t) X

def anchored (t : Table n) (X : Fin n → R) (x : Fin n) : R :=
  (2:ℂ) • T1 (two t x) X + (3:ℂ) • T2 (three t x) X + (4:ℂ) • T3 (four t x) X

variable {t : Table n}

theorem Centered.line (h : Centered u t) (X : Fin n → R) (B : R) :
    line t (fun x => X x - u x • B) = line t X := by
  rw [Tensor.line, cancel_two h.sym2 h.eq2, cancel_three h.sym3 h.eq3,
    cancel_four h.sym4 h.eq4, Tensor.line]

theorem Centered.anchored (h : Centered u t) (X : Fin n → R) (B : R) (x : Fin n) :
    anchored t (fun y => X y - u y • B) x = anchored t X x := by
  rw [Tensor.anchored, cancel_one (h.eq2 x), cancel_two (h.sym3.tail x) (h.eq3 x),
    cancel_three (h.sym4.tail x) (h.eq4 x), Tensor.anchored]

theorem Bracket.line {M J : R} {X : Fin n → R} {x : Fin n} (g : Bracket M J X x)
    (h : Centered u t) : diff M (line t X) = J * anchored t X x := by
  simp only [Tensor.line, anchored, diff_add, g.two h.sym2, g.three h.sym3,
    g.four h.sym4, mul_add, mul_smul_comm]

lemma commute_line {B : R} {X : Fin n → R} (h : ∀ x, Commute B (X x)) (t : Table n) :
    Commute B (line t X) :=
  ((commute_two h _).add_right (commute_three h _)).add_right (commute_four h _)

lemma commute_anchored {B : R} {X : Fin n → R} (h : ∀ x, Commute B (X x))
    (t : Table n) (x : Fin n) : Commute B (anchored t X x) := by
  show B * anchored t X x = anchored t X x * B
  simp only [anchored, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    (commute_one h (two t x)).eq, (commute_two h (three t x)).eq,
    (commute_three h (four t x)).eq]

theorem line_sum (t : Table n) (X : Fin n → R) :
    line t X = ∑ x, ∑ y, ∑ a, t x y a • ((row x y a).map X).prod := by
  simp only [line, T1, T2, T3, T4, row, Fintype.sum_option, Fintype.sum_prod_type, suffix,
    Option.toList_none, Option.toList_some, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Finset.mul_sum, mul_smul_comm, mul_one, sum_add_distrib, two, three, four]
  abel

theorem anchored_sum (t : Table n) (X : Fin n → R) (x : Fin n) :
    anchored t X x = ∑ y, ∑ a, ((len a:ℂ) * t x y a) • ((y :: suffix a).map X).prod := by
  simp only [anchored, T1, T2, T3, Fintype.sum_option, Fintype.sum_prod_type, len, suffix,
    Option.toList_none, Option.toList_some, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Finset.mul_sum, mul_smul_comm, mul_one, sum_add_distrib, two, three, four,
    smul_sum, smul_smul, List.length_cons, List.length_nil]
  norm_num
  abel

end Tensor

end

end SteinerMaxima
