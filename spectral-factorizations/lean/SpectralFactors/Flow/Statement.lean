module

public import SpectralFactors.Graph.Incidences

@[expose] public section

/-! Integer degree demands in an expanding bipartite graph. -/

namespace SpectralFactors.Flow

open Finset Real
open scoped Classical

noncomputable section

/-- The vertex set supporting the graph is finite. No finiteness of the
ambient type or parity of the support size is required. -/
def Prescribed : Prop :=
  ∀ {V : Type} {J : Edges V} {U A : Finset V} {g : V → ℤ} {z β b : ℝ},
    Simple J → Carried J U → cut J A = J → Expands J U b →
    0 ≤ b → 0 ≤ β → β ≤ z → z ≤ 1 - β →
    (∑ x ∈ U ∩ A, g x) = (∑ x ∈ U \ A, g x) →
    (∀ x ∈ U, |(g x : ℝ) - z * deg J x| ≤ β * b) →
      ∃ K ⊆ J, ∀ x ∈ U, (deg K x : ℤ) = g x

end

end SpectralFactors.Flow
