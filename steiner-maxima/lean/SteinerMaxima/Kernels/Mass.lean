module

public import SteinerMaxima.Kernels.Collision
public import SteinerMaxima.Kernels.Control

@[expose] public section

/-! The complete row bounds and the regularity of the normalized rows. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

theorem envelope_mass (hn : 0 < n) (ht : Envelope t) (hc : Centered u t) : Mass t := by
  refine ⟨ht.pair hn,?_,?_⟩
  · intro x y z w
    cases w with
    | none => exact hc.sym3.tail x y z
    | some w => exact congrFun ((hc.sym4.tail x).swap y z) w
  · intro x H
    simp only [Pinned.tail_expand,sum_add_distrib]
    apply (add_le_add (cost2 ht H x) (add_le_add (cost3 hn ht hc H x) (cost4 hn ht hc H x))).trans
    have hh := Nat.cast_nonneg (α := ℝ) H.card
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
    field_simp
    linarith

theorem regular3 (hp : Point u a) (hb : Pair u a B) (hc : Triple u B C)
    (ht : Envelope (rows3 u a B C)) :
    Rank.Regular u (rows3 u a B C) (1-a) := by
  have he := centered3 hp hb hc
  exact regular hp hb (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
    (e := 1) (S := residue3 (axis u) a (residue2 (axis u) a B) C)
    (Q := 0) rfl he ht (envelope_mass hp.pos ht he)

theorem regular4 (hp : Point u a) (hb : Pair u a B) (hc : Triple u B C) (hd : Quad u C D)
    (ht : Envelope (rows4 u a B C D)) :
    Rank.Regular u (rows4 u a B C D) (1-a) := by
  have he := centered4 hp hb hc hd
  let R := residue2 (axis u) a B
  let S := residue3 (axis u) a R C
  exact regular hp hb (by norm_num : (0:ℝ) ≤ 6) (by norm_num)
    (e := 4) (S := S) (Q := residue4 (axis u) a R S D) rfl he ht (envelope_mass hp.pos ht he)

end

end SteinerMaxima.Kernels
