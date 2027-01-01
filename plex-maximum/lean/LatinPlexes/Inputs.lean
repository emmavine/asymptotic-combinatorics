module

public import LatinPlexes.Statement
public import NearTransversals.Statement

@[expose] public section

/-! Weights on copies and two estimates at full size. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 latinFactor Polystochastic permanent kappa)

/-- Index the r copies of each of the n original letters. -/
def copies (n r : ℕ) : Fin r × Fin n ≃ Fin (r*n) := finProdFinEquiv

def base {n r : ℕ} (x : Fin (r*n)) : Fin n := ((copies n r).symm x).2

def slot {n r : ℕ} (x : Fin (r*n)) : Fin r := ((copies n r).symm x).1

def flat {n : ℕ} (L : Square n) (r : ℕ) : Array3 (r*n) :=
  fun x y z => if L (base x) (base y) = base z then (1:ℝ)/r else 0

def Supported {n : ℕ} (L : Square n) (r : ℕ) (T : Array3 (r*n)) : Prop :=
  (∀ x y z, L (base x) (base y) ≠ base z → T x y z = 0) ∧
  ∀ x y z, flat L r x y z ≤ 2 * T x y z

def GroupInput : Prop :=
  ∀ r : ℕ, 1 ≤ r → Even r → ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (G : Type) [Group G] (e : G ≃ Fin n) (T : Array3 (r*n)),
    Polystochastic T → Supported (table e) r T →
      |permanent T (r*n) / ((Nat.card (Abelianization G) : ℝ) * latinFactor (r*n) (r*n))
        - Real.exp (-(kappa T) / 2)| ≤ δ

/-- A flat slice perpendicular to any of the three coordinate axes. -/
def FlatSlice {N : ℕ} (S : Array3 N) : Prop :=
  (∃ x, ∀ y z, S x y z = 1/(N:ℝ)) ∨
  (∃ y, ∀ x z, S x y z = 1/(N:ℝ)) ∨
  (∃ z, ∀ x y, S x y z = 1/(N:ℝ))

def SliceInput : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Array3 N, Polystochastic S →
    FlatSlice S → permanent S N ≤ δ * N * latinFactor N N

end

end LatinPlexes
