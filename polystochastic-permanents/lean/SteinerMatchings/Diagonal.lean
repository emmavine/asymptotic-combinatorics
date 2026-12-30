module

public import SteinerMatchings.Reading
public import SteinerMatchings.Saturation.Basic

@[expose] public section

/-! The normalized diagonal contraction and its limiting signed phase. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Diagonal

variable {n : ℕ}

def pair (v z : Vec (Fin n)) : ℂ :=
  -(∑ x, conj (Directions.scaled v x)^2 * Sectors.cross v z x ^ 2) / (n:ℂ)

def signal (v : Vec (Fin n)) : ℂ :=
  (∏ x, conj (Directions.scaled v x)) * ((∑ x, Directions.phase v x ^ 2) / (n:ℂ))

def moment (j : ℕ) (v : Vec (Fin n)) : ℂ :=
  Localization.bracket n
    (fun z => pair v z ^ j * Laws.linear z ^ 2 * herm v z ^ (n-(2*j+2)))
    (Laws.test ∅)

def Asymptotic : Prop :=
  ∀ (j : ℕ) (K : ℝ), 0 ≤ K → ∀ e : ℝ, 0 < e → ∃ N : ℕ, 2*j + 2 ≤ N ∧
  ∀ n ≥ N, ∀ v : Vec (Fin n), energy v = 1 → Laws.linear v = 0 →
    (∀ x, Directions.amplitude v x ≤ 2) →
    (∑ x, Words.defect (Directions.scaled v x)) ≤ K →
    ‖(n:ℂ) * moment j v + signal v‖ ≤ e

end Diagonal

end

end SteinerMatchings
