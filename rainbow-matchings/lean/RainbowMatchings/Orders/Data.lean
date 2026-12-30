module

public import RainbowMatchings.Orders.Input
public import RainbowMatchings.Orders.Log
public import RainbowMatchings.Equation.Tests

@[expose] public section

/-! The finite analytic and algebraic estimates needed for the expansion. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Orders

/-- The window, the Euler equation, and a margin for its end terms. -/
structure Data (h L : ℕ) (C R : ℝ) (f w : ℕ → ℝ) : Prop where
  start : f 0 = 1
  cap : ∀ j ≤ L, |f j| ≤ C * (1/16:ℝ)^j
  zero : w 1 = 0
  bounded : ∀ i < 4*h+2, |((i:ℝ)+1) * w (i+1)| ≤ C
  approx : ∀ j ≤ L, |((j:ℝ)+1) * f (j+1) -
      ∑ i ∈ range (4*h+2), (((i:ℝ)+1) * w (i+1)) * back f i j| ≤
      C * (1/16:ℝ)^j * R
  late : ∀ j ≥ L, (1/4:ℝ)^j ≤ R
  big : 1 ≤ C
  pos : 0 ≤ R

def testSum (P : ℕ → Polynomial ℝ) (h n L : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ r ∈ range (h+1), Equation.moment L f (fun j => (P r).eval (j:ℝ)) / (n:ℝ)^r

def EulerEstimate : Prop :=
  ∀ (P : ℕ → Polynomial ℝ) (h : ℕ) (C : ℝ), 1 ≤ C →
  ∃ K : ℝ, 0 ≤ K ∧ ∀ {n L : ℕ} {R : ℝ} {f w : ℕ → ℝ}, 1 ≤ n → Data h L C R f w →
    |testSum P h n L f - expansion P h n w| ≤ K * R

def ProductEstimate : Prop :=
  ∀ P, Multipliers P → ∀ (h : ℕ) (C : ℝ), 1 ≤ C →
  ∃ K : ℝ, 0 ≤ K ∧ ∀ {n L : ℕ} {f : ℕ → ℝ}, 1 ≤ n → 16*L ≤ n →
    (∀ j ≤ L, |f j| ≤ C * (1/16:ℝ)^j) →
    |(∑ j ∈ range (L+1), D n j * f j) - testSum P h n L f| ≤ K / (n:ℝ)^(h+1)

def TailEstimate : Prop :=
  ∀ d : ℕ, 16 ≤ d → ∀ p : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    (∀ j ≥ n/d, (1/4:ℝ)^j ≤ 1/(n:ℝ)^p) ∧
    ∀ m : ℕ, n = 2*m → ∀ (s : Fin n) (χ : Coloring n), Factorization s χ →
      |ratio s χ m - window s χ d| ≤ 1/(n:ℝ)^p

end Orders

end

end RainbowMatchings
