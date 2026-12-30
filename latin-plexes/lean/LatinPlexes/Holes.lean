module

public import LatinPlexes.Data

@[expose] public section

/-! A uniform bound for diagonals omitting two prescribed letters in the same part. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)

def avoiding (N k : ℕ) (i : Fin 3) (a b : Fin N) : Finset (Finset (Entry N)) :=
  (diagonals N k).filter (fun D => ∀ e ∈ D, axis i e ≠ a ∧ axis i e ≠ b)

def HoleBound : Prop :=
  ∀ h : ℕ, 2 ≤ h → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ T : Array3 N,
    Polystochastic T → ∀ i : Fin 3, ∀ a b : Fin N, a ≠ b →
      (N : ℝ) * (∑ D ∈ avoiding N (N-h) i a b, ∏ e ∈ D, T e.1 e.2.1 e.2.2) ≤
        ε * latinFactor N (N-h)

end

end LatinPlexes
