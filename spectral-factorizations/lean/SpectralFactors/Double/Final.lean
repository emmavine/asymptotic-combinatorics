module

public import SpectralFactors.Double.Transversal
public import SpectralFactors.Double.Slices
public import SpectralFactors.Double.Loss

@[expose] public section

/-! Expansion of the double cover and its restrictions. -/

namespace SpectralFactors.Double

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] {G : Edges V} {U A : Finset V} {u b : ℝ} {d : ℕ}

theorem lowerBound : LowerBound := lower_of_slices slices simple

theorem far (hs : Simple G) (hr : Regular G d) (hu : 0 < u) (hu' : u ≤ 1)
    (he : Expands G univ (u*d/2)) (hn : ¬ Near G u) :
    Expands (copies G) univ (u^2*d/8) :=
  lowerBound hs hr hu hu' he hn

theorem descend (hs : Simple G) (hu : Carried G U)
    (he : Expands (copies G) (tube U) b) : Expands G U b :=
  descend_of_boundary tubeBoundary hs hu he

theorem transfer (hs : Simple G) (hu : Carried G U)
    (he : Expands (induced (copies G) (transversal U A)) (transversal U A) b) :
    Expands (cut G A) U b :=
  transfer_of_boundary transversalBoundary hs hu he
end

end SpectralFactors.Double
