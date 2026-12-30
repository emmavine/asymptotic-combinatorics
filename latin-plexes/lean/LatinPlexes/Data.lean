module

public import LatinPlexes.Inputs

@[expose] public section

/-! Projections onto the cells of the original square and normalized counting problems. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)

/-- Coordinate projection on a triple. -/
def axis {N : ℕ} (i : Fin 3) (e : Entry N) : Fin N :=
  ![e.1,e.2.1,e.2.2] i

def cell {n r : ℕ} (e : Entry (r*n)) : Cell n := (base e.1,base e.2.1)

def above {n r : ℕ} (L : Square n) (e : Entry (r*n)) : Prop :=
  L (base e.1) (base e.2.1) = base e.2.2

def lifted {n : ℕ} (L : Square n) (r k : ℕ) : Finset (Finset (Entry (r*n))) :=
  (diagonals (r*n) k).filter fun D => ∀ e ∈ D, above L e

def simple {n : ℕ} (L : Square n) (r k : ℕ) : Finset (Finset (Entry (r*n))) :=
  (lifted L r k).filter fun D => Set.InjOn cell (↑D : Set (Entry (r*n)))

def volume (n r k : ℕ) : ℝ := (r : ℝ)^k * latinFactor (r*n) k

/-- A common estimate for all deformations of a single table. -/
def Test {n : ℕ} (L : Square n) (r k : ℕ) (b δ : ℝ) : Prop :=
  ∀ T : Array3 (r*n), Polystochastic T → Supported L r T →
    |permanent T k / (b * latinFactor (r*n) k) - Real.exp (-(kappa T)/2)| ≤ δ

/-- The factor for the absence of repeated base cells. -/
def Transfer : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℕ, 1 ≤ n → ∀ L : Square n, IsLatin L → ∀ k ≤ r*n, ∀ b : ℝ, 1 ≤ b →
      Test L r k b δ →
      |((simple L r k).card : ℝ) / (b * volume n r k) - correction r| ≤ ε

/-- Recovering the ordinary count from the simple lifted count. -/
def Unweight : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ h : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ L : Square n, IsLatin L → let k := r*n-h
    |(count L r k : ℝ) * (r.factorial : ℝ)^(3*n) - (simple L r k).card| ≤ ε * volume n r k

/-- All fixed positive deficits, including a single unused copy. -/
def PartialInput : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ h : ℕ, 1 ≤ h → ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ L : Square n, Test L r (r*n-h) 1 δ

end

end LatinPlexes
