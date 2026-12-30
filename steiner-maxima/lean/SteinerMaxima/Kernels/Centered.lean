module

public import SteinerMaxima.Kernels.Arrays
public import SteinerMaxima.Kernels.Centering

@[expose] public section

/-! Turning the symmetric centered residues into normalized rows. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

variable {R : Vec2 n} {S : Vec3 n} {Q : Vec4 n} {c e : ℝ}

theorem centered_array (hR : Sym2 R) (hS : Sym3 S) (hQ : Sym4 Q)
    (h2 : Zero2 u R) (h3 : Zero3 u S) (h4 : Zero4 u Q) :
    Centered u (array c e R S Q) := by
  refine ⟨sym_array2 hR,sym_array3 hS,sym_array4 hQ,?_,?_,?_⟩
  · intro x
    have hh : ∑ y, R x y*u y = 0 := by simpa only [T1,smul_eq_mul] using h2 x
    simp only [array2,mul_assoc,← mul_sum,hh,mul_zero]
  · intro x y
    have hh : ∑ z, S x y z*u z = 0 := by simpa only [T1,smul_eq_mul] using h3 x y
    simp only [array3,mul_assoc,← mul_sum,hh,mul_zero]
  · intro x y z
    have hh : ∑ w, Q x y z w*u w = 0 := by simpa only [T1,smul_eq_mul] using h4 x y z
    simp only [array4,mul_assoc,← mul_sum,hh,mul_zero]

def rows3 (u : Phase n) (a : ℝ) (B : Vec2 n) (C : Vec3 n) : Shift.Table n :=
  let R := residue2 (axis u) a B
  let S := residue3 (axis u) a R C
  array 3 1 R S 0

def rows4 (u : Phase n) (a : ℝ) (B : Vec2 n) (C : Vec3 n) (D : Vec4 n) : Shift.Table n :=
  let R := residue2 (axis u) a B
  let S := residue3 (axis u) a R C
  array 6 4 R S (residue4 (axis u) a R S D)

theorem centered3 (hp : Point u a) (hb : Pair u a B) (hc : Triple u B C) :
    Centered u (rows3 u a B C) := by
  have hR := sym_residue2 (axis u) a hb.sym
  have hS := sym_residue3 (axis u) a hR hc.sym
  have hQ : Sym4 (0 : Vec4 n) :=
    ⟨fun _ _ => rfl,fun _ => ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩⟩
  have h4 : Zero4 u 0 := by intro x y z; simp [T1]
  exact centered_array hR hS hQ (zero_two hp hb) (zero_three hp hb hc) h4

theorem centered4 (hp : Point u a) (hb : Pair u a B) (hc : Triple u B C) (hd : Quad u C D) :
    Centered u (rows4 u a B C D) := by
  have hR := sym_residue2 (axis u) a hb.sym
  have hS := sym_residue3 (axis u) a hR hc.sym
  have hQ := sym_residue4 (axis u) a hR hS hd.sym
  exact centered_array hR hS hQ (zero_two hp hb) (zero_three hp hb hc) (zero_four hp hb hc hd)

theorem diagonal (hb : Pair u a B) (hu : ∑ x, u x = 0) :
    Mean.Diagonal u (array c e (residue2 (axis u) a B) S Q) (1-a) c := by
  intro x
  simp only [array2,residue2,plane,axis,hb.diag hu,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_natCast]
  ring

end

end SteinerMaxima.Kernels
