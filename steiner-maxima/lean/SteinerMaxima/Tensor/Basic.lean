module

public import SteinerMaxima.Shift.Tail

@[expose] public section

/-! Ordered tensors in a complex algebra. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift

namespace Tensor

variable {n : ℕ}

abbrev Vec1 (n : ℕ) := Fin n → ℂ
abbrev Vec2 (n : ℕ) := Fin n → Vec1 n
abbrev Vec3 (n : ℕ) := Fin n → Vec2 n
abbrev Vec4 (n : ℕ) := Fin n → Vec3 n

def two (t : Table n) : Vec2 n := fun x y => t x y none

def three (t : Table n) : Vec3 n := fun x y z => t x y (some (z, none))

def four (t : Table n) : Vec4 n := fun x y z w => t x y (some (z, some w))

def Sym2 (t : Vec2 n) : Prop := ∀ x y, t x y = t y x

structure Sym3 (t : Vec3 n) : Prop where
  swap : ∀ x y, t x y = t y x
  tail : ∀ x, Sym2 (t x)

structure Sym4 (t : Vec4 n) : Prop where
  swap : ∀ x y, t x y = t y x
  tail : ∀ x, Sym3 (t x)

structure Centered (u : Phase n) (t : Table n) : Prop where
  sym2 : Sym2 (two t)
  sym3 : Sym3 (three t)
  sym4 : Sym4 (four t)
  eq2 : ∀ x, ∑ y, two t x y * u y = 0
  eq3 : ∀ x y, ∑ z, three t x y z * u z = 0
  eq4 : ∀ x y z, ∑ w, four t x y z w * u w = 0

variable {R : Type*} [Ring R] [Algebra ℂ R]

def T1 (t : Vec1 n) (X : Fin n → R) : R := ∑ x, t x • X x

def T2 (t : Vec2 n) (X : Fin n → R) : R := ∑ x, X x * T1 (t x) X

def T3 (t : Vec3 n) (X : Fin n → R) : R := ∑ x, X x * T2 (t x) X

def T4 (t : Vec4 n) (X : Fin n → R) : R := ∑ x, X x * T3 (t x) X

lemma commute_one {B : R} {X : Fin n → R} (h : ∀ x, Commute B (X x)) (t : Vec1 n) :
    Commute B (T1 t X) := by
  show B * T1 t X = T1 t X * B
  rw [T1, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, (h x).eq]

lemma commute_two {B : R} {X : Fin n → R} (h : ∀ x, Commute B (X x)) (t : Vec2 n) :
    Commute B (T2 t X) := by
  show B * T2 t X = T2 t X * B
  rw [T2, Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun x _ => ((h x).mul_right (commute_one h (t x))).eq

lemma commute_three {B : R} {X : Fin n → R} (h : ∀ x, Commute B (X x)) (t : Vec3 n) :
    Commute B (T3 t X) := by
  show B * T3 t X = T3 t X * B
  rw [T3, Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun x _ => ((h x).mul_right (commute_two h (t x))).eq

lemma commute_four {B : R} {X : Fin n → R} (h : ∀ x, Commute B (X x)) (t : Vec4 n) :
    Commute B (T4 t X) := by
  show B * T4 t X = T4 t X * B
  rw [T4, Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun x _ => ((h x).mul_right (commute_three h (t x))).eq

end Tensor

end

end SteinerMaxima
