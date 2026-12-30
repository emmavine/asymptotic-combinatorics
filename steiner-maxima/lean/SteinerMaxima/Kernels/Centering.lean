module

public import SteinerMaxima.Kernels.Linear
public import SteinerMaxima.Kernels.Amplitude

@[expose] public section

/-! Contractions of the successive remainders vanish exactly. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

def Zero2 (u : Phase n) (R : Vec2 n) : Prop := ∀ x, T1 (R x) u = 0

def Zero3 (u : Phase n) (S : Vec3 n) : Prop := ∀ x y, T1 (S x y) u = 0

def Zero4 (u : Phase n) (Q : Vec4 n) : Prop := ∀ x y z, T1 (Q x y z) u = 0

theorem Point.read (h : Point u a) : T1 (axis u) u = (n:ℂ) := by
  simpa only [T1,axis,smul_eq_mul] using h.inner

theorem zero_two (h : Point u a) (hb : Pair u a B) : Zero2 u (residue2 (axis u) a B) := by
  intro x
  have he : T1 (B x) u = (n:ℂ)*a*axis u x := by
    simpa only [T1,axis,smul_eq_mul] using hb.last x
  unfold residue2 plane
  simp only [line_sub,line_left,h.read,he]
  ring

theorem zero_three (h : Point u a) (hb : Pair u a B) (hc : Triple u B C) :
    Zero3 u (residue3 (axis u) a (residue2 (axis u) a B) C) := by
  intro x y
  let R := residue2 (axis u) a B
  have he : T1 (C x y) u = (n:ℂ)*B x y := by simpa only [T1,smul_eq_mul] using hc.last x y
  have hz (i) : T1 (R i) u = 0 := zero_two h hb i
  change T1 (residue3 (axis u) a R C x y) u = 0
  unfold residue3 oneOfThree oneOfTwo cube plane
  simp only [line_sub,line_add,line_left,line_right,h.read,hz,he]
  unfold R residue2 plane
  ring

theorem zero_four (h : Point u a) (hb : Pair u a B) (hc : Triple u B C)
    (hd : Quad u C D) :
    let R := residue2 (axis u) a B
    let S := residue3 (axis u) a R C
    Zero4 u (residue4 (axis u) a R S D) := by
  intro R S x y z
  have he : T1 (D x y z) u = (n:ℂ)*C x y z := by
    simpa only [T1,smul_eq_mul] using hd.last x y z
  have hz (i) : T1 (R i) u = 0 := zero_two h hb i
  have hz' (i j) : T1 (S i j) u = 0 := zero_three h hb hc i j
  unfold residue4 oneOfFour twoOfFour oneOfThree oneOfTwo fourth cube plane
  simp only [line_sub,line_add,line_left,line_right,h.read,hz,hz',he]
  unfold S residue3 oneOfThree oneOfTwo cube plane
  ring

end

end SteinerMaxima.Kernels
