module

public import SpectralFactors.Repair.Final
public import SpectralFactors.Nibble.Final

@[expose] public section

/-! The lower bound for graphs far from bipartite. -/

namespace SpectralFactors.Far

open Finset Real
open scoped Classical

noncomputable section

/-- The same exponent occurs in the expansion hypothesis and in the
threshold for the number of internal edges in every bipartition. -/
def Claim : Prop :=
  BoundaryExistence →
    ∃ b : ℝ, 0 < b ∧ ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∃ d₀ : ℕ, LowerStep False b b c K d₀

/-- All restrictions on the common scale precede the choice of the graph. -/
structure Scale (d : ℕ) (x v : ℝ) : Prop where
  large : 100000 ≤ x
  degree : x^20000 ≤ d
  clock : Budget.time d ≤ x
  defect : v ≤ 1/x^1200

structure Plan (d D s : ℕ) (x v : ℝ) : Prop where
  split : D+s=d
  half : d ≤ 2*D
  upper : (s:ℝ)*x^2 ≤ d
  lower : (d:ℝ) ≤ (s:ℝ)^2
  large : x ≤ s
  base : ∃ θ L Q a ε z : ℝ,
    Reserve.Setup d s (1/x) θ L Q a ε z ∧ (s:ℝ)/x^4 ≤ a/2
  supply : ∃ ε L t Q h δ η M : ℝ,
    Repair.Setup d D s (v*d) (s/x^4) (1/x^500) ε L t Q h δ η M (s/x^4/2)
end

end SpectralFactors.Far
