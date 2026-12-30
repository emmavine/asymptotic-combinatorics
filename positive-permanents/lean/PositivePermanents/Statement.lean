module

public import ArrayPermanents.Analytic

@[expose] public section

/-! Diffuse mass, regular hypergraphs and the parity threshold. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents

variable {d n : ℕ}

/-- Probability of the cells whose entries are at most C/n. -/
def lightMass (w : Weights d n) (C : ℝ) : ℝ :=
  ∑ x ∈ univ.filter (fun x => (n:ℝ)*w x ≤ C), prob w x

def Diffuse (d : ℕ) : Prop :=
  ∀ C α : ℝ, 0 < C → 0 < α → ∃ c : ℝ, 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ w : Weights d n, Polystochastic w → α ≤ lightMass w C →
        normalized w n ≤ C/α + ε ∧ ((Even d ∨ Odd n) → c ≤ normalized w n)

/-- An edge uses one vertex in every part. -/
def Codegree (E : Finset (Cell d n)) (r : ℕ) : Prop :=
  ∀ i : Fin d, ∀ x : Cell d n, (univ.filter fun t => Function.update x i t ∈ E).card = r

def perfectCount (E : Finset (Cell d n)) : ℕ :=
  ((diagonals d n n).filter fun S => S ⊆ E).card

def DenseCounting (d : ℕ) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, (Even d ∨ Odd n) →
      ∀ (r : ℕ) (E : Finset (Cell d n)), γ*n ≤ r → Codegree E r →
        let b := (n.factorial:ℝ)^(d-1) * ((r:ℝ)/n)^n
        c*b ≤ perfectCount E ∧ (perfectCount E:ℝ) ≤ C*b

/-- Uniform second moment of the density n*w. -/
def second (w : Weights d n) : ℝ := n * density w

def DyadicLower (d : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, (∃ m : ℕ, Odd m ∧ n = 2^t*m) →
      ∀ w : Weights d n, Polystochastic w → second w ≤ (2:ℝ)^t - ε →
        c ≤ normalized w n

def DyadicExample (d : ℕ) : Prop :=
  ∀ t m : ℕ, 1 ≤ t → Odd m → ∀ n : ℕ, n = 2^t*m →
    ∃ E : Finset (Cell d n), Codegree E m ∧ perfectCount E = 0 ∧
      let w : Weights d n := fun x => if x ∈ E then 1/(m:ℝ) else 0
      Polystochastic w ∧ second w = (2:ℝ)^t ∧ permanent w n = 0

/-- Any upper bound for centered, mean-square-one test functions can be used. -/
def CenteredBound (w : Weights d n) (σ : ℝ) : Prop :=
  ∀ u : Point d n, (∀ i, ∑ t, u (i,t) = 0) →
    (∀ i, ∑ t, ‖u (i,t)‖^2 = (n:ℝ)) → level w u ≤ σ

def Spectral (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : Weights d n, Polystochastic w → ∀ σ : ℝ, CenteredBound w σ →
      |normalized w n - multiplier w| ≤ C * (1/(n:ℝ) + n*Real.exp (-(n:ℝ)*(1-σ)))

def BelowTwo (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : Weights d n, Polystochastic w → second w ≤ 2-ε →
      |normalized w n - 1| ≤ C/n

end

end PositivePermanents
