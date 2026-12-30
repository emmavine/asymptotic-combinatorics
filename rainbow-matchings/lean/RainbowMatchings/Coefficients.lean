module

public import RainbowMatchings.Statement

@[expose] public section

/-! The signed matching sums and their local equations. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ}

/-- A centred weight. Diagonal vertex pairs and the extra colour have weight zero. -/
def t (s : Fin n) (χ : Coloring n) (a b c : Fin n) : ℝ :=
  if a = b ∨ c = s then 0 else
    ((if χ a b = c then (1:ℝ) else 0) - 1 / ((n:ℝ)-1)) / n

def wt (s : Fin n) (χ : Coloring n) (e : Tile n) : ℝ := t s χ e.1 e.2.1 e.2.2

def b (s : Fin n) (χ : Coloring n) (j : ℕ) : ℝ :=
  ∑ F ∈ packings s j, ∏ e ∈ F, wt s χ e

/-- Zero extension used in the coefficient equations. -/
def back (f : ℕ → ℝ) (i j : ℕ) : ℝ := if i ≤ j then f (j-i) else 0

def gamma (χ : Coloring n) : ℝ := cycles χ / (n:ℝ)^3

def firstTerm (f : ℕ → ℝ) (j : ℕ) : ℝ := -1/2 * back f 1 j

def nextTerm (g : ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  back f 1 j + 2 * back f 2 j + (-5/2 + 4*g) * back f 3 j

/-- The window and all error constants are independent of the colouring. -/
def LocalEstimate (refined : Bool) : Prop :=
  ∃ D : ℕ, 16 ≤ D ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ (s : Fin n) (χ : Coloring n), Factorization s χ →
      |gamma χ| ≤ 1 ∧ b s χ 0 = 1 ∧ ∀ j ≤ n / D,
        |b s χ j| ≤ C * (1/16:ℝ)^j ∧
        |((j:ℝ)+1) * b s χ (j+1) - (firstTerm (b s χ) j +
          if refined then nextTerm (gamma χ) (b s χ) j / n else 0)| ≤
            C * (1/16:ℝ)^j / (n:ℝ)^(if refined then 2 else 1 : ℕ)

end

end RainbowMatchings
