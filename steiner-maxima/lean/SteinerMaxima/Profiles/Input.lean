module

public import SteinerMaxima.Deletions
public import SteinerMatchings.Directions.Charge
public import SteinerMatchings.Directions.Packing

@[expose] public section

/-! The uniform expansion for at most eight deleted points. -/

namespace SteinerMaxima

open Finset SteinerMatchings
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- A single extension of the seed works simultaneously for every admissible deletion. -/
def MainSum : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/100 ∧
  ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, 3 ≤ d → d ≤ 4 →
  ∀ E : System n, IsDesign d E →
  ∀ seed, Directions.Net (Laws.completion d E) ε seed →
  ∃ S, seed ⊆ S ∧ Directions.Net (Laws.completion d E) ε S ∧
    (S.card : ℝ) ≤ (1+ξ)*n ∧
    ∀ H : Finset (Fin n), H.card ≤ 8 → ∀ k : ℕ, d*k + H.card = n →
    ‖(count E H k : ℂ) / (mainTerm d n H.card k : ℂ) -
      (Real.exp (((d:ℝ)-1)/2 - if d = 3 then (1:ℝ)/3 else 0) : ℂ) *
      ∑ v ∈ S, (Directions.value (Laws.completion d E) v : ℂ)^k *
        ∏ x ∈ Hᶜ, conj (Directions.scaled v x)‖ ≤ ξ*n

end

end SteinerMaxima
