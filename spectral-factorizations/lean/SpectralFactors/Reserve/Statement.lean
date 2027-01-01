module

public import SpectralFactors.Bisect.Final
public import SpectralFactors.Bonds.Degrees

@[expose] public section

/-! Selecting an expanding regular reserve before the partial coloring. -/

namespace SpectralFactors.Reserve

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double Bisect

variable {V : Type}

/-- Numerical input for thinning an edge set. The mass at a vertex is
within a prescribed error of Q. The additional sampling error is δ. -/
structure Draw (d : ℕ) (p a Q δ : ℝ) : Prop where
  size : 1 ≤ d
  pos : 0 < p
  target : 0 < Q
  error : 0 < δ
  cap : δ ≤ 2*Q
  clock : 96*Budget.time d ≤ p*a
  variance : 48*Budget.time d*Q ≤ δ^2

/-- Conditions for making the sampled subgraph exactly regular. -/
structure Adjustment (Q a ε z : ℝ) (s : ℕ) : Prop where
  rate : 0 < z
  half : z ≤ 1/2
  center : |Q - s - z*Q/2| ≤ ε
  slack : 5*ε ≤ z*(a/128)
  loss : Q + ε - s ≤ a/2

structure Setup (d s : ℕ) (u θ L Q a ε z : ℝ) : Prop where
  input : 0 < u
  input_le : u ≤ 1
  thin : Draw d θ (u^2*d/8) Q ε
  prob : θ ≤ 1
  scale : Q = θ*d
  expansion : a ≤ θ*(u^2*d/8)/2
  bisect : Rules d L Q a ε (1/2)
  adjust : Adjustment Q a ε z s

def RegularReserve : Prop :=
  ∀ {V : Type} [Fintype V] {G : Edges V} {d s : ℕ} {u θ L Q a ε z : ℝ},
    Setup d s u θ L Q a ε z → Simple G → Regular G d → Even (Fintype.card V) →
    Expands G univ (u*d/2) → ¬ Near G u →
    ∃ R ⊆ G, Regular R s ∧ Expands (copies R) univ (a/2)
end

end SpectralFactors.Reserve
