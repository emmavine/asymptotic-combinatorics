module

public import PositivePermanents.Statement

@[expose] public section

/-! Exact binomial mixture and two uniform profiles for full diagonals. -/

namespace PositivePermanents.Mixture

open Finset ArrayPermanents
open scoped BigOperators Classical

noncomputable section

variable {d n : ℕ}

def mix (w : Weights d n) (ρ : ℝ) : Weights d n :=
  fun x => ρ * w x + (1-ρ)/n

def curve (w : Weights d n) (ρ : ℝ) : ℝ :=
  if d = 3 then Real.exp (-(density w * ρ^2)/2) else 1

/-- The coefficient of the contribution with exactly k retained cells. -/
def binomial (m : ℕ) (ρ : ℝ) (k : ℕ) : ℝ :=
  (m.choose k:ℝ) * ρ^k * (1-ρ)^(m-k)

/-- The polynomial identity has no positivity restrictions on the entries or the parameter. -/
def Exact (d : ℕ) : Prop :=
  ∀ (n : ℕ) (w : Weights d n) (ρ : ℝ),
    normalized (mix w ρ) n = ∑ k ∈ range (n+1), binomial n ρ k * normalized w k

def Profiles (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : Weights d n, Polystochastic w → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      let W := mix w ρ
      let R := C*(1-ρ^n)/Real.sqrt ((n:ℝ)^(d-2))
      |normalized W n - ρ^n*normalized w n - (1-ρ^n)*multiplier W| ≤ R ∧
      |normalized W n - ρ^n*normalized w n - curve w ρ + ρ^n*multiplier w| ≤ R

end

end PositivePermanents.Mixture
