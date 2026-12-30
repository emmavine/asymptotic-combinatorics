module

public import SteinerMaxima.Kernels.Mass
public import SteinerMaxima.Kernels.Matches
public import SteinerMaxima.Kernels.LocalBounds
public import SteinerMaxima.Kernels.Formula
public import SteinerMaxima.Kernels.TwoRows

@[expose] public section

/-! The centered rows give a witness in each arity. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

open SteinerMatchings.Saturation

theorem build3 : Build 3 := by
  intro m hm F hF e he y hy
  let z := Directions.scaled y
  let b := value (Laws.completion 3 F) y
  let K := lower3 (raw3 F) z
  have hp : Point z b := point hm (by decide) (by decide) hF he hy
  have hk : Pair z b K := pair3 hm hF hy hp
  have ht : Triple z K (raw3 F) := triple hp.pos (sym3 F) z
  have hw := regular3 hp hk ht (envelope3 hp hk (by omega) hF)
  refine ⟨rows3 z b K (raw3 F),hw,?_,fun _ => array_short _ _ _ _,formula_three hp.pos F y K⟩
  intro hl
  have hm' : ∑ i, z i = 0 := sum_scaled_zero hl
  rw [show (3:ℕ).choose 2 = 3 by decide]
  refine ⟨hw,by norm_num,by norm_num,?_,⟨weights F,?_⟩⟩
  · exact diagonal (e := 1) (Q := 0)
      (S := residue3 (axis z) b (residue2 (axis z) b K) (raw3 F)) hk hm'
  · exact match3 (by omega) hF hy hp hk

theorem build4 : Build 4 := by
  intro m hm F hF e he y hy
  let z := Directions.scaled y
  let b := value (Laws.completion 4 F) y
  let J := lower4 (raw4 F) z
  let K := lower3 J z
  have hp : Point z b := point hm (by decide) (by decide) hF he hy
  have hk : Pair z b K := pair4 hm hF hy
  have ht : Triple z K J := triple hp.pos (lower4_sym (sym4 F) z) z
  have hq : Quad z J (raw4 F) := quad hp.pos (sym4 F) z
  have hj : ∀ i j k, ‖J i j k‖ ≤ 2 := third_bound4 hp (by omega) hF
  have hw := regular4 hp hk ht hq (envelope4 hp hk hj (by omega) hF)
  refine ⟨rows4 z b K J (raw4 F),hw,?_,fun h => by omega,formula_four hp.pos F y K J⟩
  intro hl
  have hm' : ∑ i, z i = 0 := sum_scaled_zero hl
  rw [show (4:ℕ).choose 2 = 6 by decide]
  refine ⟨hw,by norm_num,by norm_num,?_,⟨0,?_⟩⟩
  · let R := residue2 (axis z) b K
    let S := residue3 (axis z) b R J
    exact diagonal (e := 4) (Q := residue4 (axis z) b R S (raw4 F)) (S := S) hk hm'
  · exact match4 hp hk hj (raw4 F)

end

end SteinerMaxima.Kernels
