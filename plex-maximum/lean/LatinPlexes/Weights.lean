module

public import LatinPlexes.Data

@[expose] public section

/-! Weights that undo the multiplicity of a simple projection. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

def deficit {n : ℕ} (L : Square n) (r : ℕ) (S : Finset (Cell n))
    (i : Fin 3) (x : Fin n) : ℕ := r - degree L S i x

def cost {n : ℕ} (L : Square n) (r : ℕ) (S : Finset (Cell n)) : ℕ :=
  ∏ i : Fin 3, ∏ x : Fin n, Nat.factorial (deficit L r S i x)

def ExactLifts : Prop :=
  ∀ n r k : ℕ, ∀ L : Square n,
    (∀ D ∈ simple L r k, D.image cell ∈ plexes L r k) ∧
    (∑ D ∈ simple L r k, cost L r (D.image cell)) =
      count L r k * r.factorial^(3*n)

end

end LatinPlexes
