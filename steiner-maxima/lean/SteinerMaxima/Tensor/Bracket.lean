module

public import SteinerMaxima.Tensor.Cancel

@[expose] public section

/-! Differentiating a symmetric tensor by a commutator. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift

namespace Tensor

variable {n : ℕ}
variable {R : Type*} [Ring R] [Algebra ℂ R]

def diff (M A : R) : R := M * A - A * M

lemma diff_prod (M A B : R) : diff M (A * B) = diff M A * B + A * diff M B := by
  simp only [diff, sub_mul, mul_sub, mul_assoc]
  abel

lemma diff_smul (M A : R) (z : ℂ) : diff M (z • A) = z • diff M A := by
  rw [diff, mul_smul_comm, smul_mul_assoc, ← smul_sub, diff]

lemma diff_sum {ι : Type*} (M : R) (s : Finset ι) (f : ι → R) :
    diff M (∑ i ∈ s, f i) = ∑ i ∈ s, diff M (f i) := by
  simp only [diff, Finset.mul_sum, Finset.sum_mul, sum_sub_distrib]

lemma diff_add (M A B : R) : diff M (A+B) = diff M A + diff M B := by
  simp only [diff, mul_add, add_mul]
  abel

structure Bracket (M J : R) (X : Fin n → R) (x : Fin n) : Prop where
  same : diff M (X x) = J
  other : ∀ y, y ≠ x → diff M (X y) = 0
  commute : ∀ y, Commute J (X y)

variable {M J : R} {X : Fin n → R} {x : Fin n}

lemma Bracket.leading (h : Bracket M J X x) (Y : Fin n → R) :
    diff M (∑ y, X y * Y y) = J * Y x + ∑ y, X y * diff M (Y y) := by
  rw [diff_sum]
  simp only [diff_prod, sum_add_distrib]
  congr 1
  rw [sum_eq_single x, h.same]
  · intro y _ hne
    rw [h.other y hne, zero_mul]
  · simp

lemma Bracket.one (h : Bracket M J X x) (t : Vec1 n) :
    diff M (T1 t X) = t x • J := by
  simp only [T1, diff_sum, diff_smul]
  rw [sum_eq_single x, h.same]
  · intro y _ hne
    rw [h.other y hne, smul_zero]
  · simp

lemma Bracket.two (h : Bracket M J X x) {t : Vec2 n} (s : Sym2 t) :
    diff M (T2 t X) = (2:ℂ) • (J * T1 (t x) X) := by
  rw [T2, h.leading, two_smul]
  congr 1
  rw [T1, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [h.one, s y x, mul_smul_comm, mul_smul_comm, (h.commute y).eq]

lemma Bracket.three (h : Bracket M J X x) {t : Vec3 n} (s : Sym3 t) :
    diff M (T3 t X) = (3:ℂ) • (J * T2 (t x) X) := by
  rw [T3, h.leading, show (3:ℂ) = 1+2 by norm_num, add_smul, one_smul]
  congr 1
  rw [T2, mul_sum, smul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [h.two (s.tail y), s.swap y x, mul_smul_comm, ← mul_assoc, ← mul_assoc,
    (h.commute y).eq]

lemma Bracket.four (h : Bracket M J X x) {t : Vec4 n} (s : Sym4 t) :
    diff M (T4 t X) = (4:ℂ) • (J * T3 (t x) X) := by
  rw [T4, h.leading, show (4:ℂ) = 1+3 by norm_num, add_smul, one_smul]
  congr 1
  rw [T3, mul_sum, smul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [h.three (s.tail y), s.swap y x, mul_smul_comm, ← mul_assoc, ← mul_assoc,
    (h.commute y).eq]

end Tensor

end

end SteinerMaxima
