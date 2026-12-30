module

public import RainbowMatchings.Model.Means

@[expose] public section

/-! One common control for changes in the two blocks. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi

namespace Model

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

variable {v : Space (Twin n)} {u : ℝ}

def quiet (χ : Coloring n) (v : Space (Twin n)) (u : ℝ) :=
  ‖v‖ ≤ u ∨ ‖quadraticMap χ v v‖ ≤ u^2

theorem slot (h : Factorization s χ) (hu : 0 ≤ u) (hv : quiet χ v u)
    (i : Fin 2) (y z : Plane n) :
    ‖Slices.triple (types χ i) (writeVec (blocks (readVec v) i))
      (writeVec y) (writeVec z)‖ ≤ u*‖writeVec y‖*‖writeVec z‖ := by
  have H := (stack_valid h).sharp v (pad i (writeVec y)) (pad i (writeVec z)) hu hv
  rw [triple, pad_norm, pad_norm] at H
  exact H

theorem first_slot (h : Factorization s χ) (hu : 0 ≤ u) (hv : quiet χ v u)
    (y z : Plane n) :
    ‖tr χ (blocks (readVec v) 0) y z‖ ≤ u*‖writeVec y‖*‖writeVec z‖ := by
  rw [tr_eq]
  exact slot h hu hv 0 y z

theorem last_slot (h : Factorization s χ) (hu : 0 ≤ u) (hv : quiet χ v u)
    (x y : Plane n) :
    ‖tr χ x y (blocks (readVec v) 1)‖ ≤ u*‖writeVec x‖*‖writeVec y‖ := by
  rw [tr_rot]
  exact slot h hu hv 1 x y

theorem small_vertex (h : Factorization s χ) (hu : 0 ≤ u) (hv : quiet χ v u) :
    ‖Laws.linear (blocks (readVec v) 0)‖ ≤ u := by
  simpa only [tr_v,Laws.center_norm (Fin.pos s),mul_one] using
    first_slot h hu hv (Laws.center n) (Laws.center n)

theorem small_colour (h : Factorization s χ) (hu : 0 ≤ u) (hv : quiet χ v u) :
    ‖Laws.linear (blocks (readVec v) 1)‖ ≤ u := by
  simpa only [tr_w h,Laws.center_norm (Fin.pos s),mul_one] using
    last_slot h hu hv (Laws.center n) (Laws.center n)

theorem small_alt (hn : 2 ≤ n) (h : Factorization s χ) (hu : 0 ≤ u) (hv : quiet χ v u) :
    ‖alt s (blocks (readVec v) 1)‖ ≤ 4*u := by
  refine alt_aux hn _ (small_colour h hu hv) ?_
  simpa only [tr_e h,single_norm,mul_one] using last_slot h hu hv (Pi.single s 1) (Pi.single s 1)

end Model

end

end RainbowMatchings
