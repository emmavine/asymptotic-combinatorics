module

public import LatinPlexes.Mean.Remainder

@[expose] public section

/-! Uniform transfer from deformed permanents to simple lifts. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Pivot Tensor Fibres

namespace Mean

/-- Simple lifted diagonals have asymptotic weight given by the full correction factor. -/
theorem transfer : Transfer := by
  intro r hr ε he
  obtain ⟨δ,hd,hδ⟩ := Series.uniform (radius_pos hr) (radius_le hr) (beta r) (alpha r) he
  refine ⟨min 1 δ, lt_min zero_lt_one hd,fun n hn L hL k hk b hb htest => ?_⟩
  have ht : Test L r k b δ :=
    fun T hp hs => (htest T hp hs).trans (min_le_right _ _)
  have hc := hδ _ (boxed hn hr hk hL hb htest (min_le_left _ _))
    (fun _ ht₁ ht₂ => series_error hn hr hk hL hb ht ht₁ ht₂)
  rw [coeff,level_zero,← correction_eq] at hc
  exact hc

end Mean

end

end LatinPlexes
