module

public import SpectralFactors.Double.Final
public import SpectralFactors.Budget.Guard

@[expose] public section

/-! Exact bisections with degree and expansion control. -/

namespace SpectralFactors.Bisect

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double

variable {V : Type}

/-- Degree accuracy on the indicated support. -/
def Close (G : Edges V) (U : Finset V) (Q ε : ℝ) : Prop :=
  ∀ x ∈ U, |(deg G x : ℝ) - Q| ≤ ε

/-- Sufficient inequalities for taking a density-p vertex sample. -/
structure Rules (d : ℕ) (L Q a ε p : ℝ) : Prop where
  size : 4 ≤ d
  large : 1000 ≤ L
  clock : Budget.time d ≤ L
  scale : L^30 ≤ Q
  cap : 2*Q ≤ d
  gap : a ≤ Q/2
  positive : 8 ≤ a
  probability : 0 < p
  probability_le : p ≤ 1
  width : 128*Q ≤ L*(p*a)
  error : 0 < ε
  margin : ε ≤ Q/2
  variance : 16*Budget.time d*Q ≤ ε^2

/-- The selected half has tightly controlled degree sum and an expanding cut. -/
structure Half (G : Edges V) (U A : Finset V) (a ε : ℝ) : Prop where
  inside : A ⊆ U
  balanced : A.card = (U \ A).card
  discrepancy :
    |(∑ x ∈ A, (deg G x : ℝ)) - ∑ x ∈ U \ A, (deg G x : ℝ)| ≤ 2*ε
  expansion : Expands (cut G A) U (a/128)
  degrees : ∀ x ∈ U, |(deg (cut G A) x : ℝ) - (deg G x : ℝ)/2| ≤ ε

def Bisection : Prop :=
  ∀ {V : Type} [Fintype V] {G : Edges V} {U : Finset V}
    {d : ℕ} {L Q a ε : ℝ}, Rules d L Q a ε (1/2) →
    Simple G → Carried G U → Even U.card → Close G U Q ε →
    Expands (copies G) (tube U) a → ∃ A, Half G U A a ε
end

end SpectralFactors.Bisect
