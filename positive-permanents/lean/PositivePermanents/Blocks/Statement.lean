module

public import ArrayPermanents.Extrema.LocalLaw
public import ArrayPermanents.Extrema.Coefficients

@[expose] public section

/-! Uniform lower bound for the independent defect law. -/

namespace PositivePermanents.Blocks

open ArrayPermanents ArrayPermanents.Extrema

def LawPositive (d : ℕ) : Prop :=
  ∀ Q : ℕ, ∀ C : ℝ, 1 ≤ C →
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n, Polystochastic w →
      ∀ (G : Type) [AddCommGroup G] [Fintype G] (a : Labels d n G) (E : Finset (Coord d n)),
        Fintype.card G ≤ Q → cost w a ≤ C →
        (∀ χ ≠ (0 : AddChar G ℂ), ∀ i, ‖coeff a χ i‖ ≤ 4*C) →
        (∀ q m : ℕ, 0 < q → q ≤ Fintype.card G → n = q*m → Even d ∨ Odd q ∨ Even m) →
        η ≤ law w a E

end PositivePermanents.Blocks
