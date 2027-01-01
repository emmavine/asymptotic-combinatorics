module

/- Adapted from ProperPlex/Colors/Families.lean of the library ProperPlex. -/

public import Splitting.Port.Colors.Cost
public import ProperPlex.Probabilities.Families

/-! # Laws with their cost, and the statement that they exist for both families -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Finset Selection Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {m : ℕ}
    {A : E → Finset V} {n r ρ : ℕ} {α η : ℝ} {k : Fin m → ℕ}

/-- Common exceptional sets, the law, and the cost estimate. -/
def ColorLaws (A : E → Finset V) (n r ρ : ℕ) (α : ℝ) (k : Fin m → ℕ) (η : ℝ) : Prop :=
  ∃ X G, Common A n r X G ∧ ∃ b p, Law A n r ρ α k b (active A X) G p ∧
    ∃ d : E → ℝ, (∀ e i, p e i ≤ ((k i : ℝ) / ρ) * Real.exp (d e)) ∧
      (∑ e, d e) ≤ η * Fintype.card E

theorem ColorLaws.witness (hl : ColorLaws A n r ρ α k η)
    (hm : ∀ X G, Common A n r X G → ∀ b p, Law A n r ρ α k b (active A X) G p →
        Real.exp (-η * Fintype.card E) ≤ mass A k p) : ProductWitness A ρ k η := by
  obtain ⟨X, G, hc, b, p, hl, hd⟩ := hl
  exact hl.witness hd (hm X G hc b p hl)

/-- The input of the analysis. For sizes at least αρ there is a law whose probabilities on
active cells are bounded below by a smaller positive constant. No part is large. -/
def SplitLaws : Prop :=
  ∀ α : ℝ, 0 < α → ∃ β : ℝ, 0 < β ∧ β ≤ α ∧ ∀ m : ℕ, 2 ≤ m → ∀ η : ℝ, 0 < η →
    ∃ R : ℕ, ∀ n r : ℕ, Scale n r → R ≤ r →
      (∀ L : Square n, IsLatin L → ∀ k : Fin m → ℕ,
        Splitting.Sizes α n (latinOK n) k → ColorLaws (latin L) n r n β k η) ∧
      (∀ B : System n, IsSteiner B → ∀ k : Fin m → ℕ,
        Splitting.Sizes α ((n - 1) / 2) (steinerOK n) k →
          ColorLaws (steiner B) n r ((n - 1) / 2) β k η)

end ProperPlex

end
