module

public import SteinerMaxima.Kernels.Residues

@[expose] public section

/-! Normalization of the small ordered tensors into a single table. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

def array (c e : ℝ) (R : Vec2 n) (S : Vec3 n) (Q : Vec4 n) : Shift.Table n :=
  fun x y j =>
  match j with
  | none => (c:ℂ)/n * R x y
  | some (z,none) => (e:ℂ)/(n:ℂ)^2 * S x y z
  | some (z,some w) => (1:ℂ)/(n:ℂ)^3 * Q x y z w

variable {R : Vec2 n} {S : Vec3 n} {Q : Vec4 n} {c e : ℝ}

theorem array2 (c e : ℝ) (R : Vec2 n) (S : Vec3 n) (Q : Vec4 n) :
    two (array c e R S Q) = fun x y => (c:ℂ)/n * R x y := rfl

theorem array3 (c e : ℝ) (R : Vec2 n) (S : Vec3 n) (Q : Vec4 n) :
    three (array c e R S Q) = fun x y z => (e:ℂ)/(n:ℂ)^2 * S x y z := rfl

theorem array4 (c e : ℝ) (R : Vec2 n) (S : Vec3 n) (Q : Vec4 n) :
    four (array c e R S Q) = fun x y z w => (1:ℂ)/(n:ℂ)^3 * Q x y z w := rfl

theorem array_short (c e : ℝ) (R : Vec2 n) (S : Vec3 n) :
    four (array c e R S 0) = 0 := by
  funext x y z w
  simp [array4]

theorem sym_array2 (h : Sym2 R) : Sym2 (two (array c e R S Q)) := by
  intro x y
  rw [array2]
  dsimp only
  rw [h]

theorem sym_array3 (h : Sym3 S) : Sym3 (three (array c e R S Q)) := by
  rw [array3]
  constructor
  · intro x y
    funext z
    rw [h.swap]
  · intro x y z
    dsimp only
    rw [h.tail x]

theorem sym_array4 (h : Sym4 Q) : Sym4 (four (array c e R S Q)) := by
  rw [array4]
  constructor
  · intro x y
    funext z w
    rw [h.swap]
  · intro x
    constructor
    · intro y z
      funext w
      rw [(h.tail x).swap]
    · intro y z w
      dsimp only
      rw [(h.tail x).tail y]

end

end SteinerMaxima.Kernels
