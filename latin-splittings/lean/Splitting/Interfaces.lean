module

public import Splitting.Relations
public import Splitting.Port.Final.Closure

@[expose] public section

/-! # From the balanced weight to the law of the colours -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities Transfer

/-- A balanced weight gives a law for all colours, after a transfer to congruences
with a real target. Proved in `Law.lean`. -/
def Assembly : Prop :=
  ∀ α : ℝ, 0 < α → ∃ β : ℝ, 0 < β ∧ β ≤ α ∧ ∀ m : ℕ, 2 ≤ m → ∀ η : ℝ, 0 < η →
    ∃ R : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      {A : E → Finset V} {n r ρ q w : ℕ} {ok : ℕ → Prop} {Γ : Gauges A ok} {C : ℝ}
      {s : Stage V E r} {W : E → ℝ} {k : Fin m → ℕ},
      Scale n r → R ≤ r → C ≤ (r : ℝ) ^ 2 → Geometry A n ρ q w → ok 0 →
        ArithmeticLaw A n q w (r ^ 50) ok → s.Final C n q A Γ ((n : ℝ) ^ 20) →
        Balanced A n ρ q w s W → Sizes α ρ ok k → ColorLaws A n r ρ β k η

end Splitting

end
