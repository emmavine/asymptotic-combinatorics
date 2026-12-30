module

public import SteinerMaxima.Read.Letters

@[expose] public section

/-! Operator representation on all powers of the axial linear form. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour SteinerMatchings SteinerMatchings.Directions SteinerMatchings.Localization SteinerMatchings.Design Shift Tensor

namespace Read

variable {n : ℕ}
variable {v : Vec (Fin n)} {m q : ℕ} {P Q : Vec (Fin n) → ℂ} {H : Site n}

abbrev End (n : ℕ) := Module.End ℂ (Shift.Field n)

/-- An operator representing a homogeneous form on all axial powers. -/
structure Rep (v : Vec (Fin n)) (q : ℕ) (Q : Vec (Fin n) → ℂ) (M : End n) : Prop where
  plain : ∀ s, Plain n (q+s) (fun z => Q z * herm v z^s)
  read : ∀ (s : ℕ) (H : Site n), H.card + (q+s) = n →
    bracket (q+s) (fun z => Q z * herm v z^s) (Laws.test H) =
      factor n (q+s) q * M (initial (Directions.scaled v)) H ∅

variable {M : End n}

lemma Rep.poly (h : Rep v q Q M) : Contour.Poly Q := by
  simpa using (h.plain 0).poly

lemma start (hn : 0 < n) (v : Vec (Fin n)) : Rep v 0 (fun _ => 1) 1 := by
  constructor
  · intro s
    simpa using axial hn v s
  · intro s H hh
    simp only [zero_add] at hh
    simpa [factor,initial] using axis_read hn H v s hh

lemma Rep.sum {ι : Type} [Fintype ι] {F : ι → Vec (Fin n) → ℂ} {B : ι → End n}
    (h : ∀ i, Rep v q (F i) (B i)) (a : ι → ℂ) :
    Rep v q (fun z => ∑ i, a i * F i z) (∑ i, a i • B i) := by
  have he (z : Vec (Fin n)) (s : ℕ) :
      (∑ i, a i * F i z) * herm v z^s = ∑ i, a i * (F i z * herm v z^s) := by
    simp only [sum_mul, mul_assoc]
  constructor
  · intro s
    simp only [he]
    exact Plain.linear a _ fun i => (h i).plain s
  · intro s H hh
    simp only [he, LinearMap.sum_apply, Equations.field_sum, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [Sectors.bracket_sum _ (fun i z => F i z * herm v z^s) a
      (fun i _ => ((h i).plain s).poly) (test_poly H)]
    exact sum_congr rfl fun i _ => by rw [(h i).read s H hh, mul_left_comm]

lemma Rep.all {ι : Type} [Fintype ι] {F : ι → Vec (Fin n) → ℂ} {B : ι → End n}
    (h : ∀ i, Rep v q (F i) (B i)) :
    Rep v q (fun z => ∑ i, F i z) (∑ i, B i) := by
  simpa using Rep.sum h (fun _ => 1)

lemma Rep.letter (h : Rep v q Q M) (hn : 0 < n) (x : Fin n) :
    Rep v (q+1) (fun z => scaled z x * Q z) (N x * M) := by
  constructor
  · intro s
    rw [show q+1+s=q+s+1 by omega]
    simp only [mul_assoc]
    exact (h.plain s).letter hn x
  · intro s H hh
    rw [show q+1+s=q+s+1 by omega] at hh ⊢
    simp only [mul_assoc]
    rw [(h.plain s).shift hn hh x, factor_succ, Module.End.mul_apply, N_apply]
    by_cases hx : x ∈ H
    · simp [hx]
    rw [if_neg hx, if_neg hx, erase_empty, h.read s _ (by rw [card_insert_of_notMem hx]; omega),
      mul_assoc]

end Read

end

end SteinerMaxima
