module

public import SteinerMaxima.Rank.Scope
public import SteinerMaxima.Series.Sum
public import SteinerMatchings.Directions.Charge

@[expose] public section

/-! Local coefficients in the stationary direction and their uniform bounds. -/

namespace SteinerMaxima

open SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The same table provides the expansion and all bounds for the local recurrence. -/
def KernelExpansion : Prop :=
  ∀ n : ℕ, 10 ≤ n → ∀ d : ℕ, 3 ≤ d → d ≤ 4 →
  ∀ E : System n, IsDesign d E →
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/10^100 →
  ∀ v, Directions.Peak (Laws.completion d E) ε v →
  Laws.linear v = 0 ∨ v = Laws.center n →
  ∃ t : Shift.Table n,
    Rank.Regular (Directions.scaled v) t (1-Directions.value (Laws.completion d E) v) ∧
    (Laws.linear v = 0 → Rank.Profile (Directions.scaled v) t
      (1-Directions.value (Laws.completion d E) v) (d.choose 2) (Series.bonus d)) ∧
    (d = 3 → Tensor.four t = 0) ∧
    ∀ z, Laws.form (Laws.completion d E) z =
      (Directions.value (Laws.completion d E) v:ℂ) * (herm v z)^d +
        (n:ℂ)⁻¹ * (Tensor.T2 (Tensor.two t) (Directions.scaled z) * (herm v z)^(d-2) +
          Tensor.T3 (Tensor.three t) (Directions.scaled z) * (herm v z)^(d-3) +
          Tensor.T4 (Tensor.four t) (Directions.scaled z) * (herm v z)^(d-4))

end

end SteinerMaxima
