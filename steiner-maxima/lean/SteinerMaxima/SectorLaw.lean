module

public import SteinerMaxima.Series.Sum
public import SteinerMatchings.Sectors.Estimates

@[expose] public section

/-! Local estimates sufficient for the global asymptotic formula. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings

/-- A fixed cutoff for all sufficiently accurate nets. -/
def SectorLaw : Prop :=
  ∃ α η B : ℝ, 0 < α ∧ α ≤ 1/100 ∧ 0 < η ∧ 0 < B ∧
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, 3 ≤ d → d ≤ 4 →
  ∀ E : System n, IsDesign d E →
  ∀ ε : ℝ, 0 < ε → ε ≤ η →
  ∀ H : Finset (Fin n), H.card ≤ 8 → ∀ k : ℕ, d*k + H.card = n →
    let w := Laws.completion d E
    (∀ v, Directions.Peak w ε v → v = Laws.center n →
      ‖Sectors.sector w H k 0 α v‖ ≤ B) ∧
    ∀ v, Directions.Peak w ε v → Laws.linear v = 0 →
      ‖Sectors.sector w H k 0 α v - (Series.factor d:ℂ) *
        ((Directions.value w v:ℂ)^k * ∏ x ∈ Hᶜ, conj (Directions.scaled v x))‖ ≤ e

end

end SteinerMaxima
