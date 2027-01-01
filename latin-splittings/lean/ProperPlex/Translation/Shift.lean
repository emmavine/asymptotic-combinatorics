module

public import ProperPlex.Translation.Size

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

variable {ε h : ℝ} {x x' dx y y' dy : ℂ} {α β p q K₁ K₂ : ℝ}

structure Shift (B : Box Ω J) (ε h u : ℝ) (a : J) where
  τ : Ω ≃ Ω
  close : ∀ b ω, ω ∈ B.S →
    Jet ε (B.X b ω) (B.σ a b) (B.X b (τ ω)) h
  ratio : ∀ ω ∈ B.S, ∃ d : ℝ, B.μ (τ ω) = B.μ ω * d ∧
    Jet ε 1 (-(B.X a ω : ℂ)) d (u^3/8)
  near : ∀ b ω, ω ∈ B.S → |B.X b (τ ω)| ≤ 1

variable [DecidableEq Ω]

def Shift.Boundary (s : Shift B ε h u a) : Prop :=
  (∑ ω ∈ (B.S.image s.τ) \ B.S, |B.μ ω|) +
    (∑ ω ∈ B.S \ (B.S.image s.τ), |B.μ ω|) ≤ ε * (u^6/2)

structure Steps (B : Box Ω J) (ε h u : ℝ) : Prop where
  size : StepSize J ε h u
  translate : ∀ a, ∃ s : Shift B ε h u a, s.Boundary

namespace Shift

variable (s : Shift B ε h u a)
include s

theorem cube (hs : StepSize J ε h u) (hb : Bounds B L u v) (b : J)
    {ω : Ω} (hω : ω ∈ B.S) :
    |(B.X b (s.τ ω))^3 - (B.X b ω)^3 - ε*(3*B.σ a b*(B.X b ω)^2)| ≤ ε*(14*h) := by
  exact Jet.real.mp (hs.cube (s.close b ω hω) ((hb.xs b _ hω).trans hb.scale)
    ((hb.entry' a b).trans (pow_le_one₀ hb.small hb.scale)))

theorem cubic_delta (hs : StepSize J ε h u) (hb : Bounds B L u v) {ω : Ω} (hω : ω ∈ B.S) :
    |B.F (s.τ ω) - B.F ω - ε * B.D a ω| ≤ ε * (14 * Fintype.card J * h) := by
  rw [Box.F,Box.F,Box.D,Finset.mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g := fun _ => ε * (14 * h)) ?_).trans
  · rw [sum_const,nsmul_eq_mul,card_univ]
    exact le_of_eq (by ring)
  · intro b _
    rw [show B.A b * (B.X b (s.τ ω))^3 - B.A b * (B.X b ω)^3 -
      ε * (3 * B.A b * B.σ a b * (B.X b ω)^2) =
      B.A b * ((B.X b (s.τ ω))^3 - (B.X b ω)^3 - ε*(3*B.σ a b*(B.X b ω)^2)) by ring,
      abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb.coeff _)).trans (s.cube hs hb b hω)

end Shift

end

end ProperPlex.Stein
