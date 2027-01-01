module

public import SpectralFactors.Asymptotic.Rounding
public import SpectralFactors.Asymptotic.Combine
public import SpectralFactors.Gap.Rayleigh

@[expose] public section

/-! Uniform boundary and one-sided spectral consequences of the finite estimates. -/

namespace SpectralFactors.Asymptotic

open Finset Real
open scoped Classical

noncomputable section

theorem existence : FiniteExistence → BoundaryExistence :=
  existence_from threshold

theorem counting : FiniteExistence → FiniteLower → BoundaryCounting :=
  counting_from threshold combine

theorem spectralExistence (he : FiniteExistence) : Existence :=
  assemble_existence Gap.spectral (existence he)

theorem spectralCounting (he : FiniteExistence) (hl : FiniteLower) : Counting :=
  assemble_counting Gap.spectral (counting he hl)
end

end SpectralFactors.Asymptotic
