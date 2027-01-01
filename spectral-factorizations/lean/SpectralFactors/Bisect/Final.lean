module

public import SpectralFactors.Bisect.Certificates
public import SpectralFactors.Bisect.Orientation

@[expose] public section

/-! Balanced cuts selected by orienting consecutive degree pairs. -/

namespace SpectralFactors.Bisect

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double

theorem bisection : Bisection := assemble pairStep restriction

theorem halve {V : Type} [Fintype V] {G : Edges V} {U : Finset V}
    {d : ℕ} {L Q a ε : ℝ} (b : Rules d L Q a ε (1/2))
    (hs : Simple G) (hu : Carried G U) (hev : Even U.card) (hc : Close G U Q ε)
    (he : Expands (copies G) (tube U) a) : ∃ A, Half G U A a ε :=
  bisection b hs hu hev hc he
end

end SpectralFactors.Bisect
