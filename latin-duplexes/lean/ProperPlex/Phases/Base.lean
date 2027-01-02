module

public import ProperPlex.Arithmetic.Weights
public import Mathlib.Algebra.Order.Round

/-!
# Phases and their energy

All phases are represented by real lifts in turns. The energy and all
distances use the distance to the nearest integer.
-/

@[expose] public section

noncomputable section

namespace ProperPlex

open Finset

variable {V E : Type} [Fintype V] [Fintype E] {ok : ℕ → Prop}

/-- Distance to the nearest integer, in turns. -/
def turnDist (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- Energy on all cells. -/
def energy (A : E → Finset V) (θ : V → ℝ) : ℝ :=
  ∑ e, turnDist (cellSum A θ e) ^ 2

end ProperPlex

end
