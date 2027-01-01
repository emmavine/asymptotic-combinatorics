module

public import SpectralFactors.Flow.Assignment
public import SpectralFactors.Flow.Capacity
public import SpectralFactors.Flow.Decode

@[expose] public section

/-! Integral subgraphs of expanding bipartite graphs. -/

namespace SpectralFactors.Flow

open Finset Real
open scoped Classical

noncomputable section

theorem prescribedTheorem : Prescribed :=
  assemble capacity assignment decode

/-- An integer degree function balanced across the two sides can be realized
by a subgraph whenever its deviations fit into the boundary slack. -/
theorem prescribed {V : Type} {J : Edges V} {U A : Finset V}
    {g : V → ℤ} {z β b : ℝ} (hs : Simple J) (hu : Carried J U)
    (hA : cut J A = J) (he : Expands J U b)
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (h₁ : β ≤ z) (h₂ : z ≤ 1 - β)
    (hsum : (∑ x ∈ U ∩ A, g x) = (∑ x ∈ U \ A, g x))
    (herr : ∀ x ∈ U, |(g x : ℝ) - z * deg J x| ≤ β * b) :
    ∃ K ⊆ J, ∀ x ∈ U, (deg K x : ℤ) = g x :=
  prescribedTheorem hs hu hA he hb hβ h₁ h₂ hsum herr
end

end SpectralFactors.Flow
