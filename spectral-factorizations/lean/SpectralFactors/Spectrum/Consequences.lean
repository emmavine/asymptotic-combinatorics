module

public import SpectralFactors.Spectrum.Rayleigh

@[expose] public section

/-! Transfer of the thresholds to the adjacency spectrum. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Matrix

namespace Spectrum

variable {V : Type} [Fintype V] {G : Edges V} {d : ℕ} {u : ℝ}

theorem transfer_existence (he : Existence) : EigenExistence := by
  obtain ⟨a,ha,d₀,h⟩ := he
  refine ⟨a,ha,max 1 d₀,?_⟩
  intro d hd V _ _ hv G hg hr hs
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hd
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d from h₁)
  exact h d h₂ V hv G hg hr (rayleigh hg hr h₁ (Real.rpow_pos_of_pos hp _) hs)

theorem transfer_counting (he : Counting) : EigenCounting := by
  obtain ⟨a,c,K,ha,hc,hK,d₀,h⟩ := he
  refine ⟨a,c,K,ha,hc,hK,max 1 d₀,?_⟩
  intro d hd V _ _ hv G hg hr hs
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hd
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d from h₁)
  exact h d h₂ V hv G hg hr (rayleigh hg hr h₁ (Real.rpow_pos_of_pos hp _) hs)

end Spectrum

end

end SpectralFactors
