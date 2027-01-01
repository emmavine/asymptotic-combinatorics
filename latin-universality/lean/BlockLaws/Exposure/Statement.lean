module

public import BlockLaws.Basic

@[expose] public section

namespace BlockLaws.Exposure
open Finset

/-- Two-sided bounded differences on a finite product.
    Any positive upper bound for the sum of squared differences suffices. -/
def FiniteExposure : Prop :=
  ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {p : β → ℝ},
    IsLaw p → ∀ (f : (α → β) → ℝ) (d : α → ℝ),
    (∀ a (X Y : α → β), (∀ b, b ≠ a → X b = Y b) → |f X - f Y| ≤ d a) →
    ∀ {V t : ℝ}, (∑ a, (d a)^2) ≤ V → 0 < V → 0 < t →
      mass (iid p) (fun X => t ≤ |f X - avg (iid p) f|) ≤ 2 * Real.exp (-(t^2 / (2*V)))

/-- Before conditioning on either margin. No lower bound on the colour
    probabilities, no exact line sums, and no rank assumption are required. -/
def Concentration : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {n D i j : ℕ} (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ) (H : ℝ),
    0 < n → IsLaw p → IsLaw q → Bounded A L → 1 ≤ H →
      avg (iid p) (fun X => mass (iid q) (fun Y => ¬ Good A p q H C X Y)) ≤
      C * ((n:ℝ)+1)^2 * 2^(D*i*j) * ((D:ℝ)*i*j+1)^2 * Real.exp (-(12*H^2))

example : (∑ _ : Fin 3, (1:ℝ)^2) = 3 := by simp

example : IsLaw (fun _ : Colour 0 => (1:ℝ)) := by
  constructor <;> simp [Colour]

end BlockLaws.Exposure
