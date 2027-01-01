module

public import ProperPlex.Phases.Concentration
public import ProperPlex.Phases.Gauges

/-! # A common projection for separation arguments -/

@[expose] public section

namespace ProperPlex.Phases

variable {V E : Type} [Fintype V] [Fintype E] {ok : ℕ → Prop}

/-- Select n letters on which each gauge is constant. Non-close phases
have small correlation with the constant vector along this projection. -/
structure Slice (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok) where
  index : Fin n → V
  inj : Function.Injective index
  constant : ∀ γ, Γ.mem γ → ∃ β : ℝ, ∀ x, γ (index x) = β
  far : ∀ θ, ¬Close phaseC n A Γ θ →
    ‖signal (θ ∘ index)‖ ^ 2 ≤ phaseC * (energy A θ + 1)

end ProperPlex.Phases
