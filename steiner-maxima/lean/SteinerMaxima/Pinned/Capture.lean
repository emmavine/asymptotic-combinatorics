module

public import SteinerMaxima.Pinned.Mass
public import SteinerMaxima.Fixed.Pairs

@[expose] public section

/-! The two possible orders of the released points. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed

namespace Pinned

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R : ℝ} {H S : Site n}
  {l : List (Fin n)} {x y z p q : Fin n} {a : Tail n}

def capture (F : Field n) (H S : Site n) (p q : Fin n) (l : List (Fin n)) : ℂ :=
  if S = {p,q} ∧ (l = [p,q] ∨ l = [q,p]) then F (S ∪ H) ∅ else 0

lemma capture_zero (F : Field n) (H : Site n) (p q : Fin n) (hs : z ∈ S) (hz : z ∉ l) :
    capture F H S p q l = 0 := by
  refine if_neg ?_
  rintro ⟨rfl, rfl|rfl⟩ <;> simp at hs hz <;> grind

lemma capture_order (F : Field n) (H S : Site n) (p q y z : Fin n) (hd : p ≠ q) :
    capture F H S p q [y,z] =
      (if y = p then (if z = q then (if S = {p,q} then F (S ∪ H) ∅ else 0) else 0) else 0) +
      (if y = q then (if z = p then (if S = {p,q} then F (S ∪ H) ∅ else 0) else 0) else 0) := by
  simp only [capture, List.cons.injEq, and_true]
  split_ifs <;> grind

lemma capture_sum (ht : Sym3 (three t)) (F : Field n) (H S : Site n)
    (x p q : Fin n) (hd : p ≠ q) :
    ∑ y, ∑ a, (len a:ℂ) * t x y a * capture F H S p q (y :: suffix a) =
      if S = {p,q} then 6 * three t x p q * F (S ∪ H) ∅ else 0 := by
  have he (y : Fin n) :
      ∑ a, (len a:ℂ) * t x y a * capture F H S p q (y :: suffix a) =
        ∑ z, (3:ℂ) * three t x y z * capture F H S p q [y,z] := by
    simp only [tail_expand, suffix, Option.toList_none, Option.toList_some]
    have h1 (a : Fin n) : capture F H S p q [a] = 0 := by simp [capture]
    have h3 (a b c : Fin n) : capture F H S p q [a,b,c] = 0 := by simp [capture]
    simp [h1, h3, len, suffix, three]
  simp only [he, capture_order _ _ _ _ _ _ _ hd, mul_add, mul_ite, mul_zero,
    sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
  by_cases h : S = {p,q}
  · simp only [h, if_true, ht.tail x q p]
    ring
  simp [h]

lemma paired {p q y z : Fin n} (hd : p ≠ q) (hp : p ∈ S) (hq : q ∈ S)
    (h : ∀ i ∈ S, i ∈ [y,z]) : S = {p,q} ∧ ([y,z] = [p,q] ∨ [y,z] = [q,p]) := by
  have ha := h p hp
  have hb := h q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ha hb
  have he : y = p ∧ z = q ∨ y = q ∧ z = p := by grind
  refine ⟨?_, by simp only [List.cons.injEq]; tauto⟩
  ext i
  simp only [mem_insert, mem_singleton]
  grind

lemma release (h : Small u F L C E) (hd : p ≠ q) (hp : p ∈ S) (hq : q ∈ S)
    (hs : Disjoint S H) (hl : H.card+S.card+2 ≤ L)
    (he : ∀ i ∈ S, i ∈ [y,z]) :
    ‖act (D u) [y,z] F H S - capture F H S p q [y,z]‖ ≤ 8*E := by
  obtain ⟨hS,hL⟩ := paired hd hp hq he
  have hx := disjoint_left.mp hs hp
  have hy := disjoint_left.mp hs hq
  rw [capture, if_pos ⟨hS,hL⟩, hS]
  rw [hS, card_pair hd] at hl
  rcases hL with he|he
  · rw [he, insert_union, singleton_union]
    simpa only [insert_comm] using h.complete hx hy hd (by omega)
  · rw [he, insert_union, singleton_union]
    simpa only [pair_comm] using h.complete hy hx hd.symm (by omega)

end Pinned

end

end SteinerMaxima
