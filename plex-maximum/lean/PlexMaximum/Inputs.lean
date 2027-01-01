module

public import PlexMaximum.Statement
public import PerfectCovers.Half.Statement
public import LatinPlexes.Inputs

@[expose] public section

/-! What is needed from the stationary calculation and from the two-cell estimate. -/

namespace PlexMaximum

open NearTransversals PerfectCovers Finset
open LatinPlexes (full fullScale)
open scoped Classical

noncomputable section

variable {n : ℕ}

/-- Sum of powers, before taking its real part. -/
def mass (r : ℕ) (L : Square n) (A : Finset (Point n)) : ℂ :=
  ∑ u ∈ A, (Half.weight L u)^r

def PowerFormula (r : ℕ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n, IsLatin L →
      (∃ A, Representatives (graph L) ε AllBlocks A) ∧
      ∀ A, Representatives (graph L) ε AllBlocks A →
        |(full L r : ℝ) / fullScale n r - (mass r L A).re| ≤ δ * n

/-- An estimate on every sufficiently positive perturbation, on the additive scale. -/
def CopyFormula (r : ℕ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n, IsLatin L →
      (∃ A, Representatives (graph L) ε AllBlocks A) ∧
      ∀ A, Representatives (graph L) ε AllBlocks A →
      ∀ T : Array3 (r*n), Polystochastic T → LatinPlexes.Supported L r T →
        |permanent T (r*n) / latinFactor (r*n) (r*n) -
          Real.exp (-(kappa T) / 2) * (mass r L A).re| ≤ δ * n

def Forward (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ n ≥ N, ∀ L : Square n, IsLatin L → (1-η)*top n r ≤ (full L r:ℝ) →
    ∃ A : Square n, Admissible r A ∧ (editDistance L A:ℝ) ≤ δ*n

def HalfLower (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, n % 4 = 2 →
    ∃ L : Square n, IsLatin L ∧ (1/2-δ)*top n r ≤ (full L r:ℝ)

end

end PlexMaximum
