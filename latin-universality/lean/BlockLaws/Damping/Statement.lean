module

public import BlockLaws.Transform.Statement

@[expose] public section

/-!
# Reduction to a single tilted finite sample

The real tilt and phase vectors are arbitrary functions on the colours.
The application to inner products is made only after multiplying bounds.
-/

namespace BlockLaws.Damping

open Finset

noncomputable section

def factor {α : Type} [Fintype α] (p u f : α → ℝ) : ℂ :=
  ∑ c, (p c : ℂ) * Complex.exp ((u c : ℂ) + (f c : ℂ) * Complex.I)

structure ScalarDamping : Prop where
  one : ∀ {α : Type} [Fintype α] {p u : α → ℝ} {h : ℝ},
    IsLaw p → 1 ≤ h → (∀ c, 1 ≤ h * p c) → (∀ c, |u c| ≤ 1/8) →
    ∀ (f : α → ℝ) (a b : α), a ≠ b →
    ‖factor p u f‖ ≤ ‖factor p u 0‖ * Real.exp (-(1 - Real.cos (f a - f b)) / (4*h^2))
  all : ∀ {α : Type} [Fintype α] {p u f : α → ℝ}, IsLaw p →
    avg p f = 0 → (∀ c, |u c| ≤ 1/8) → (∀ c d, |f c - f d| ≤ 3) →
    ‖factor p u f‖ ≤ ‖factor p u 0‖ * Real.exp (-avg p (fun c => (f c)^2) / 64)

example {α : Type} [Fintype α] {p : α → ℝ} (hp : IsLaw p) : factor p 0 0 = 1 := by
  simp [factor,← Complex.ofReal_sum,hp.2]

end
end BlockLaws.Damping
