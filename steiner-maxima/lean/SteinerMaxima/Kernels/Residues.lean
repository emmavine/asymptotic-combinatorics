module

public import SteinerMaxima.Kernels.Skeleton

@[expose] public section

/-! Successive subtraction of the axial terms. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

def axis (u : Phase n) : Phase n := fun i => conj (u i)

def plane (p : Phase n) : Vec2 n := fun x y => p x * p y

def cube (p : Phase n) : Vec3 n := fun x y z => p x * plane p y z

def fourth (p : Phase n) : Vec4 n := fun x y z w => p x * cube p y z w

def oneOfTwo (p q : Phase n) : Vec2 n := fun x y => p x * q y + p y * q x

def oneOfThree (p : Phase n) (B : Vec2 n) : Vec3 n :=
  fun x y z => p x * B y z + oneOfTwo p (B x) y z

def oneOfFour (p : Phase n) (C : Vec3 n) : Vec4 n :=
  fun x y z w => p x * C y z w + oneOfThree p (C x) y z w

def twoOfFour (p : Phase n) (B : Vec2 n) : Vec4 n :=
  fun x y z w => p x * oneOfThree p B y z w + oneOfThree (B x) (plane p) y z w

def residue2 (p : Phase n) (a : ℝ) (B : Vec2 n) : Vec2 n :=
  fun x y => B x y - a * plane p x y

def residue3 (p : Phase n) (a : ℝ) (R : Vec2 n) (C : Vec3 n) : Vec3 n :=
  fun x y z => C x y z - oneOfThree p R x y z - a * cube p x y z

def residue4 (p : Phase n) (a : ℝ) (R : Vec2 n) (S : Vec3 n) (D : Vec4 n) : Vec4 n :=
  fun x y z w => D x y z w - oneOfFour p S x y z w - twoOfFour p R x y z w -
    a * fourth p x y z w

theorem sym_residue2 (p : Phase n) (a : ℝ) (hb : Sym2 B) : Sym2 (residue2 p a B) := by
  intro x y
  rw [residue2,residue2,hb x y,plane,plane,mul_comm (p x)]

theorem sym_residue3 (p : Phase n) (a : ℝ) (hb : Sym2 B) (hc : Sym3 C) :
    Sym3 (residue3 p a B C) := by
  constructor
  · intro x y
    funext z
    simp only [residue3,oneOfThree,oneOfTwo,cube,plane]
    rw [hb x y,hc.swap x y]
    ring
  · intro x y z
    simp only [residue3,oneOfThree,oneOfTwo,cube,plane]
    rw [hb y z,hc.tail x y z]
    ring

theorem sym_residue4 (p : Phase n) (a : ℝ) (hb : Sym2 B) (hc : Sym3 C) (hd : Sym4 D) :
    Sym4 (residue4 p a B C D) := by
  constructor
  · intro x y
    funext z w
    simp only [residue4,oneOfFour,twoOfFour,oneOfThree,oneOfTwo,fourth,cube,plane]
    rw [hb x y,hc.swap x y,hd.swap x y]
    ring
  · intro x
    constructor
    · intro y z
      funext w
      simp only [residue4,oneOfFour,twoOfFour,oneOfThree,oneOfTwo,fourth,cube,plane]
      rw [hb y z,hc.swap y z,hc.tail x y z,(hd.tail x).swap y z]
      ring
    · intro y z w
      simp only [residue4,oneOfFour,twoOfFour,oneOfThree,oneOfTwo,fourth,cube,plane]
      rw [hb z w,hc.tail x z w,hc.tail y z w,(hd.tail x).tail y z w]
      ring

end

end SteinerMaxima.Kernels
