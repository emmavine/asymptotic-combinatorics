module

public import SteinerMaxima.Kernels.Majorants

@[expose] public section

/-! Summing the pointwise bounds over the last slot. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

theorem envelope3 (hp : Point u a) (hb : Pair u a B) (hn : 3 ≤ n) (hE : IsDesign 3 E) :
    Envelope (rows3 u a B (raw3 E)) := by
  constructor
  · exact small_two hp hb (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  · intro x y
    simpa only [pow_one] using line_bound hp.pos 1 (small_three3 hp hb E x y) (line3 hn hE x y)
  · intro x y z
    simp only [rows3,array_short,Pi.zero_apply,norm_zero,sum_const_zero]
    positivity
  · intro x y
    have hh := small_three3 hp hb E x y y
    rw [repeated_last3] at hh
    exact hh.trans_eq (by ring)
  · intro x y z
    simp only [rows3,array_short,Pi.zero_apply,norm_zero]
    positivity

theorem envelope4 (hp : Point u a) (hb : Pair u a B) (hc : ∀ i j k, ‖C i j k‖ ≤ 2)
    (hn : 4 ≤ n) (hE : IsDesign 4 E) : Envelope (rows4 u a B C (raw4 E)) := by
  constructor
  · exact small_two hp hb (by norm_num : (0:ℝ) ≤ 6) (by norm_num)
  · intro x y
    simpa only [pow_one] using flat_bound hp.pos 1 (small_three4 hp hb hc (raw4 E) x y)
  · intro x y z
    exact line_bound hp.pos 2 (small_four4 hp hb hc E x y z) (line4 hn hE x y z)
  · intro x y
    exact small_three4 hp hb hc (raw4 E) x y y
  · intro x y z
    have hh := small_four4 hp hb hc E x y z z
    rw [repeated_last4] at hh
    exact hh.trans_eq (by ring)

end

end SteinerMaxima.Kernels
