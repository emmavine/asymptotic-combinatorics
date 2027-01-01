module

public import SpectralFactors.NearCount.Lower
public import SpectralFactors.Asymptotic.Statement

@[expose] public section

/-! Finite estimates feeding the uniform asymptotic statements. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace NearCount

/-- Existence at a finite separated scale. -/
theorem existence : Asymptotic.FiniteExistence := by
  intro R d z V _ _ he G hg hr hx
  exact SpectralFactors.Zero.Frame.finite_existence z he hg hr hx

/-- The counting estimate needed when the maximum cut is nearly spanning. -/
theorem counting : Asymptotic.FiniteLower := by
  intro R d z V _ _ he G hg hr hx hn
  exact SpectralFactors.Zero.Frame.finite_lower z he hg hr hx hn

end NearCount

end

end SpectralFactors
