module

public import SteinerMaxima.Pinned.Basic
public import SteinerMaxima.Fixed.Pairs

@[expose] public section

/-! Restriction of the three tensors to repeated words. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned

namespace FreeRows

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R P : ℝ} {H : Site n}
  {l : List (Fin n)} {x y z w : Fin n} {a : Tail n}

def repeats (l : List (Fin n)) : ℝ := if l.Nodup then 0 else 1

lemma repeats_eq (x y : Fin n) (a : Tail n) :
    repeats (row x y a) = bad {x} y a := by
  have he : (row x y a).Nodup ↔ Clear {x} (y::suffix a) := by
    rw [← row_clear]
    simp [Clear]
  simp only [repeats, bad, he]

lemma repeats_nonneg (l : List (Fin n)) : 0 ≤ repeats l := by
  unfold repeats; split <;> norm_num

def cut (t : Table n) : Table n :=
  fun x y a => if (row x y a).Nodup then 0 else t x y a

lemma norm_cut (t : Table n) (x y : Fin n) (a : Tail n) :
    ‖cut t x y a‖ = ‖t x y a‖ * repeats (row x y a) := by
  unfold cut repeats
  split <;> simp

lemma cut_bound (hm : Mass t) (x : Fin n) :
    ∑ y, ∑ a, ‖cut t x y a‖ ≤ 200000 / (n:ℝ) := by
  simp only [norm_cut, repeats_eq]
  convert hm.collision x {x} using 1
  norm_num

lemma keep_eq {P Q : Prop} [Decidable P] [Decidable Q] {a b : ℂ}
    (h : P ↔ Q) (e : a=b) : (if P then 0 else a) = if Q then 0 else b := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (mt h.mpr hp), e]

lemma cut_two (hs : Sym2 (two t)) : Sym2 (two (cut t)) := by
  intro x y
  have he := hs x y
  simp only [two] at he ⊢
  simp [cut, row, suffix, he, eq_comm]

lemma cut_three (hs : Sym3 (three t)) : Sym3 (three (cut t)) := by
  constructor
  · intro x y
    funext z
    have he := congrFun (hs.swap x y) z
    simp only [three] at he ⊢
    have ha := (List.Perm.swap y x [z]).nodup_iff
    unfold cut
    apply keep_eq
    · exact ha
    · exact he
  · intro x y z
    have he := hs.tail x y z
    simp only [three] at he ⊢
    have ha := ((List.Perm.swap z y []).cons x).nodup_iff
    unfold cut
    apply keep_eq
    · exact ha
    · exact he

lemma cut_four (hs : Sym4 (four t)) : Sym4 (four (cut t)) := by
  constructor
  · intro x y
    funext z w
    have he := congrFun (congrFun (hs.swap x y) z) w
    simp only [four] at he ⊢
    have ha := (List.Perm.swap y x [z,w]).nodup_iff
    unfold cut
    apply keep_eq
    · exact ha
    · exact he
  · intro x
    constructor
    · intro y z
      funext w
      have he := congrFun ((hs.tail x).swap y z) w
      simp only [four] at he ⊢
      have ha := ((List.Perm.swap z y [w]).cons x).nodup_iff
      unfold cut
      apply keep_eq
      · exact ha
      · exact he
    · intro y z w
      have he := (hs.tail x).tail y z w
      simp only [four] at he ⊢
      have ha := (((List.Perm.swap w z []).cons y).cons x).nodup_iff
      unfold cut
      apply keep_eq
      · exact ha
      · exact he

end FreeRows

end

end SteinerMaxima
