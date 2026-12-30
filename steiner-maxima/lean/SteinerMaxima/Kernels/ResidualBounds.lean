module

public import SteinerMaxima.Kernels.Residues
public import SteinerMaxima.Kernels.Amplitude

@[expose] public section

/-! Absolute bounds on the lower-order terms removed by centering. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

variable {p q : Phase n} {A H : ℝ}

theorem bounded_mul {x y : ℂ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ H) : ‖x*y‖ ≤ A*H := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem bounded_add {x y : ℂ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ H) : ‖x+y‖ ≤ A+H :=
  (norm_add_le _ _).trans (add_le_add hx hy)

theorem bounded_sub {x y : ℂ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ H) : ‖x-y‖ ≤ A+H :=
  (norm_sub_le _ _).trans (add_le_add hx hy)

theorem bound_two (hp : ∀ i, ‖p i‖ ≤ A) (hq : ∀ i, ‖q i‖ ≤ H) (x y : Fin n) :
    ‖oneOfTwo p q x y‖ ≤ 2*A*H := by
  exact (bounded_add (bounded_mul (hp x) (hq y)) (bounded_mul (hp y) (hq x))).trans_eq (by ring)

theorem bound_three (hp : ∀ i, ‖p i‖ ≤ A) (hb : ∀ i j, ‖B i j‖ ≤ H) (x y z : Fin n) :
    ‖oneOfThree p B x y z‖ ≤ 3*A*H := by
  exact (bounded_add (bounded_mul (hp x) (hb y z)) (bound_two hp (hb x) y z)).trans_eq (by ring)

theorem bound_four (hp : ∀ i, ‖p i‖ ≤ A) (hc : ∀ i j k, ‖C i j k‖ ≤ H) (x y z w : Fin n) :
    ‖oneOfFour p C x y z w‖ ≤ 4*A*H := by
  exact (bounded_add (bounded_mul (hp x) (hc y z w))
    (bound_three hp (hc x) y z w)).trans_eq (by ring)

theorem bound_pairs (hp : ∀ i, ‖p i‖ ≤ A) (hb : ∀ i j, ‖B i j‖ ≤ H) (x y z w : Fin n) :
    ‖twoOfFour p B x y z w‖ ≤ 6*A^2*H := by
  have hh (i j) : ‖plane p i j‖ ≤ A*A := bounded_mul (hp i) (hp j)
  exact (bounded_add (bounded_mul (hp x) (bound_three hp hb y z w))
    (bound_three (hb x) hh y z w)).trans_eq (by ring)

theorem Point.axis_bound (h : Point u a) (x : Fin n) : ‖axis u x‖ ≤ 2 := by
  rw [axis,Complex.norm_conj]
  exact h.bounded x

theorem bound_residue2 (h : Point u a) (hb : Pair u a B) (x y : Fin n) :
    ‖residue2 (axis u) a B x y‖ ≤ 8 := by
  exact (bounded_sub (hb.bounded x y) (bounded_mul h.norm
    (bounded_mul (h.axis_bound x) (h.axis_bound y)))).trans (by norm_num)

theorem bound_difference3 (h : Point u a) (hb : Pair u a B) (C : Vec3 n) (x y z : Fin n) :
    ‖residue3 (axis u) a (residue2 (axis u) a B) C x y z - C x y z‖ ≤ 56 := by
  have he (r s t : ℂ) : r-s-t-r = -(s+t) := by ring
  rw [residue3,he,norm_neg]
  exact (bounded_add (bound_three h.axis_bound (bound_residue2 h hb) x y z)
    (bounded_mul h.norm (bounded_mul (h.axis_bound x)
      (bounded_mul (h.axis_bound y) (h.axis_bound z))))).trans (by norm_num)

theorem bound_residue3 (h : Point u a) (hb : Pair u a B) (C : Vec3 n) (x y z : Fin n) :
    ‖residue3 (axis u) a (residue2 (axis u) a B) C x y z‖ ≤ ‖C x y z‖ + 56 := by
  have he := bound_difference3 h hb C x y z
  linarith [norm_sub_norm_le (residue3 (axis u) a (residue2 (axis u) a B) C x y z) (C x y z)]

theorem bound_residue4 (h : Point u a) (hb : Pair u a B) (hc : ∀ x y z, ‖C x y z‖ ≤ 2)
    (D : Vec4 n) (x y z w : Fin n) :
    let R := residue2 (axis u) a B
    let S := residue3 (axis u) a R C
    ‖residue4 (axis u) a R S D x y z w‖ ≤ ‖D x y z w‖ + 672 := by
  intro R S
  have hs (i j k) : ‖S i j k‖ ≤ 58 :=
    (bound_residue3 h hb C i j k).trans (by linarith [hc i j k])
  have ht := bounded_sub (le_refl ‖D x y z w‖) (bound_four h.axis_bound hs x y z w)
  have he := bounded_sub ht (bound_pairs h.axis_bound (bound_residue2 h hb) x y z w)
  exact (bounded_sub he (bounded_mul h.norm (bounded_mul (h.axis_bound x)
    (bounded_mul (h.axis_bound y) (bounded_mul (h.axis_bound z) (h.axis_bound w)))))).trans
    (by linarith)

end

end SteinerMaxima.Kernels
