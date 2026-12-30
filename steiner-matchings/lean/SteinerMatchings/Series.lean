module

public import SteinerMatchings.Budget.Damping

@[expose] public section

/-! A uniform summation criterion for the remaining scalar estimates. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Directions Rows

namespace Series

def major (d : ℕ) (B : ℝ) (j : ℕ) : ℝ :=
  B*(1/2:ℝ)^j + ((d.choose 2:ℕ):ℝ)^j / j.factorial

def Convergence : Prop :=
  ∀ (d : ℕ) (B e : ℝ), 4 ≤ d → 0 < B → 0 < e →
  ∃ (J : ℕ) (K δ : ℝ), 0 ≤ K ∧ 0 < δ ∧
  ∀ (k : ℕ) (x : ℕ → ℂ) (z : ℝ), 0 ≤ z →
    (∀ j ≤ k, ‖x j‖ ≤ major d B j * Real.exp (-z/(8*d))) →
    (z ≤ K → ∀ j ≤ k, j ≤ J → ‖x j‖ ≤ δ) →
    ‖∑ j ∈ range (k+1), x j‖ ≤ e


end Series

end

end SteinerMatchings
