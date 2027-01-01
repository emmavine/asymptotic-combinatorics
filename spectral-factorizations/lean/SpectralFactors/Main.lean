module

public import SpectralFactors.NearCount.Final
public import SpectralFactors.Asymptotic.Final
public import SpectralFactors.Gap.Maximum
public import SpectralFactors.Spectrum.Consequences

@[expose] public section

/-! One-factorizations with a one-sided spectral hypothesis. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The existence statement under an edge expansion condition. -/
theorem boundary_existence : BoundaryExistence :=
  Asymptotic.existence NearCount.existence

/-- Even-order regular graphs of sufficiently large degree satisfying the
signed spectral hypothesis admit an ordered one-factorization. -/
theorem existence : Existence := assemble_existence Gap.spectral boundary_existence

/-- A uniform two-sided estimate using edge expansion alone. -/
theorem boundary_counting : BoundaryCounting :=
  Asymptotic.counting NearCount.existence NearCount.counting

/-- Uniform asymptotic enumeration with no bound on the bottom eigenvalue. -/
theorem counting : Counting := assemble_counting Gap.spectral boundary_counting

/-- Existence with the ordered second eigenvalue of the adjacency matrix. -/
theorem eigen_existence : EigenExistence := Spectrum.transfer_existence existence

/-- Uniform count with the ordered second eigenvalue of the adjacency matrix. -/
theorem eigen_counting : EigenCounting := Spectrum.transfer_counting counting

end

end SpectralFactors
