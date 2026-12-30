module

public import SteinerMaxima.Kernels.ResidualBounds
public import SteinerMaxima.Kernels.Envelope

@[expose] public section

/-! Pointwise bounds on the normalized coefficients for each arity. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

variable {S : Vec3 n} {Q : Vec4 n} {c e : ℝ}

theorem small_two (hp : Point u a) (hb : Pair u a B) (hc : 0 ≤ c) (hc' : c ≤ 6)
    (x y : Fin n) : ‖two (array c e (residue2 (axis u) a B) S Q) x y‖ ≤ 1001/(n:ℝ) := by
  simp only [array2,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,
    Complex.norm_natCast,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_le_mul hc' (bound_residue2 hp hb x y)
      (norm_nonneg _) (by norm_num)).trans (by norm_num)) (Nat.cast_nonneg _)

theorem close3 (hp : Point u a) (hb : Pair u a B) (E : System n) (x y z : Fin n) :
    ‖three (rows3 u a B (raw3 E)) x y z - raw3 E x y z / (n:ℂ)^2‖ ≤ 56/(n:ℝ)^2 := by
  unfold rows3
  simp only [array3,Complex.ofReal_one,one_div,inv_mul_eq_div,← sub_div,norm_div,norm_pow,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (bound_difference3 hp hb (raw3 E) x y z) (sq_nonneg _)

theorem small_three3 (hp : Point u a) (hb : Pair u a B) (E : System n) (x y z : Fin n) :
    ‖three (rows3 u a B (raw3 E)) x y z‖ ≤ (w3 E x y z + 1000)/(n:ℝ)^2 := by
  have hh := (norm_sub_norm_le _ _).trans (close3 hp hb E x y z)
  rw [norm_div,norm_pow,Complex.norm_natCast,raw3,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (w3_nonneg _ _ _ _)] at hh
  rw [add_div]
  linarith [div_le_div_of_nonneg_right (by norm_num : (56:ℝ) ≤ 1000) (sq_nonneg (n:ℝ))]

theorem small_three4 (hp : Point u a) (hb : Pair u a B) (hc : ∀ i j k, ‖C i j k‖ ≤ 2)
    (D : Vec4 n) (x y z : Fin n) :
    ‖three (rows4 u a B C D) x y z‖ ≤ 1001/(n:ℝ)^2 := by
  unfold rows4
  simp only [array3,norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_natCast,div_mul_eq_mul_div]
  norm_num
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [bound_residue3 hp hb C x y z,hc x y z]

theorem small_four4 (hp : Point u a) (hb : Pair u a B) (hc : ∀ i j k, ‖C i j k‖ ≤ 2)
    (E : System n) (x y z w : Fin n) :
    ‖four (rows4 u a B C (raw4 E)) x y z w‖ ≤ (w4 E x y z w + 1000)/(n:ℝ)^3 := by
  unfold rows4
  simp only [array4,one_div,inv_mul_eq_div,norm_div,norm_pow,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (bound_residue4 hp hb hc (raw4 E) x y z w).trans
  rw [raw4,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (w4_nonneg _ _ _ _ _)]
  linarith

end

end SteinerMaxima.Kernels
