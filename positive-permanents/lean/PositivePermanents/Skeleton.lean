module

public import PositivePermanents.Statement
public import PositivePermanents.Blocks.Statement

@[expose] public section

/-! The two inputs for simultaneous uniform bounds. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents

variable {d n : ℕ}

/-- A nonnegative subarray that carries fixed mass and has bounded relative energy. -/
def Witness (w : Weights d n) (α D : ℝ) : Prop :=
  ∃ v : Weights d n, (∀ x, 0 ≤ v x) ∧ v ≤ w ∧
    α ≤ ∑ x, prob v x ∧ second v ≤ D * (∑ x, prob v x)^2

def Safe (d n Q : ℕ) : Prop :=
  ∀ q m : ℕ, 0 < q → q ≤ Q → n = q*m → Even d ∨ Odd q ∨ Even m

/-- Unit scale, before division by the order. The cutoff is a fixed fraction. -/
def Accurate (d : ℕ) : Prop :=
  ∃ F : ℝ, 1 ≤ F ∧ ∀ t : ℝ, 0 < t → ∀ Q : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n, Polystochastic w →
      ∃ A, Family w F A ∧
        ((keep w A (n*t)).card ≤ Q →
          ‖(normalized w n:ℂ) - (multiplier w:ℂ) * ∑ u ∈ keep w A (n*t), weight w u‖ ≤ ε)

def Few (d : ℕ) : Prop :=
  ∀ (α D F : ℝ) (Q : ℕ), 0 < α → 0 < D → 1 ≤ F → D < Q+1 →
    ∃ t : ℝ, 0 < t ∧ ∀ n : ℕ, 0 < n → ∀ w : Weights d n, Polystochastic w →
      Witness w α D → ∀ A, Family w F A → (keep w A (n*t)).card ≤ Q

def Window (w : Weights d n) (Q : ℕ) (c ε : ℝ) : Prop :=
  normalized w n ≤ Q+ε ∧ (Safe d n Q → c ≤ normalized w n)

def Bounded (d : ℕ) : Prop :=
  ∀ (α D : ℝ) (Q : ℕ), 0 < α → 0 < D → D < Q+1 → ∃ c : ℝ, 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n, Polystochastic w →
      Witness w α D → Window w Q c ε

theorem assemble (hd : 3 ≤ d) (ha : Accurate d) (hf : Few d) (hp : Blocks.LawPositive d)
    (hb : 3 ≤ d → Accurate d → Few d → Blocks.LawPositive d → Bounded d)
    (hw : Bounded d → Diffuse d) (he : Diffuse d → DenseCounting d)
    (ht : Bounded d → DyadicLower d) :
    Diffuse d ∧ DenseCounting d ∧ DyadicLower d := by
  have h := hb hd ha hf hp
  exact ⟨hw h,he (hw h),ht h⟩

end

end PositivePermanents
