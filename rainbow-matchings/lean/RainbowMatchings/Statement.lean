module

public import Mathlib

@[expose] public section

/-! Perfect rainbow matchings in a one-factorization of the complete graph. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The diagonal carries an extra symbol, unused on the edges. -/
abbrev Coloring (n : ℕ) := Fin n → Fin n → Fin n

variable {n : ℕ}

/-- Deleting the diagonal gives a one-factorization with the other n−1 colours. -/
structure Factorization (s : Fin n) (χ : Coloring n) : Prop where
  symm : ∀ a b, χ a b = χ b a
  diag : ∀ a, χ a a = s
  row : ∀ a, Function.Bijective (χ a)

/-- An edge in increasing order together with its assigned colour. -/
abbrev Tile (n : ℕ) := Fin n × Fin n × Fin n

def ends (e : Tile n) : Finset (Fin n) := {e.1, e.2.1}

def compatible (e f : Tile n) : Prop :=
  Disjoint (ends e) (ends f) ∧ e.2.2 ≠ f.2.2

/-- All packings before enforcing the actual colours. -/
def packings (s : Fin n) (j : ℕ) : Finset (Finset (Tile n)) :=
  (univ.powersetCard j).filter fun F =>
    (∀ e ∈ F, e.1 < e.2.1 ∧ e.2.2 ≠ s) ∧ (F : Set (Tile n)).Pairwise compatible

/-- Each perfect rainbow matching gives one such set, with no ordering of its edges. -/
def rainbowCount (s : Fin n) (χ : Coloring n) (m : ℕ) : ℕ :=
  ((packings s m).filter fun F => ∀ e ∈ F, χ e.1 e.2.1 = e.2.2).card

/-- The cycle is a,b,v,u. Each unordered cycle has eight rooted traversals. -/
def cycles (χ : Coloring n) : ℝ :=
  (∑ a, ∑ b, ∑ u, ∑ v,
    if a ≠ b ∧ u ≠ v ∧ a ≠ u ∧ b ≠ v ∧ a ≠ v ∧ b ≠ u ∧
        χ a b = χ u v ∧ χ a u = χ b v then (1 : ℝ) else 0) / 8

/-- Number of unrestricted perfect matchings times the probability of distinct colours. -/
def reference (n m : ℕ) : ℝ :=
  n.factorial / ((m.factorial : ℝ) * 2^m) *
    ((n-1).descFactorial m / ((n:ℝ)-1)^m)

def ratio (s : Fin n) (χ : Coloring n) (m : ℕ) : ℝ :=
  rainbowCount s χ m / reference n m

/-- Uniform asymptotic formula over all one-factorizations. -/
def Leading : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n = 2*m →
    ∀ (s : Fin n) (χ : Coloring n), Factorization s χ →
      |ratio s χ m - Real.exp (-1/4)| ≤ ε

/-- Uniform first correction, with an absolute error constant. -/
def Corrected : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n = 2*m →
    ∀ (s : Fin n) (χ : Coloring n), Factorization s χ →
      |ratio s χ m - Real.exp (-1/4) *
        (1 + (-1/3 + cycles χ / (n:ℝ)^3) / n)| ≤ C / (n:ℝ)^2

end

end RainbowMatchings
