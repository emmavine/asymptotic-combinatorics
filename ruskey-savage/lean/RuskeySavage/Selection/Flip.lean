module

public import RuskeySavage.Selection.FromReadings
public import RuskeySavage.Selection.TreeReading

@[expose] public section

/-!
# Exchanging the two parities of a rooted forest
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SimpleGraph RuskeySavage Combined Filter Topology

/-- The same rooted forest with the two parities exchanged. -/
def SForest.flip {V : Type*} [Fintype V] [DecidableEq V] (F : SForest V) (h : ∀ v, F.q v ≤ 1 / 36) :
    SForest V :=
  { F with
    isP := fun v => !F.isP v
    isP_par := fun v u p => by rw [F.isP_par v u p]
    q_small := fun v _ => h v }

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))}

end Combined.Draw
