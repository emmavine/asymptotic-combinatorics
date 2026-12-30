module

public import PositivePermanents.Mixture.Statement

@[expose] public section

/-! Upper and lower deviations under a pointwise lower bound. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Mixture Filter Real
open scoped Topology

namespace Noise

variable {d n : ℕ} {w W : Weights d n} {δ ρ C ε : ℝ}

def Admissible (δ : ℝ) (W : Weights d n) : Prop :=
  Polystochastic W ∧ ∀ x, δ/n ≤ W x

def errors (d n : ℕ) (δ : ℝ) : Set ℝ :=
  {z | ∃ W : Weights d n, Admissible δ W ∧ z = |normalized W n - multiplier W|}

def deficits (d n : ℕ) (δ : ℝ) : Set ℝ :=
  {z | ∃ W : Weights d n, Admissible δ W ∧ z = max (multiplier W - normalized W n) 0}

def values (d n : ℕ) (δ : ℝ) : Set ℝ :=
  {z | ∃ W : Weights d n, Admissible δ W ∧ z = normalized W n}

def worst (d n : ℕ) (δ : ℝ) : ℝ := sSup (errors d n δ)

def shortfall (d n : ℕ) (δ : ℝ) : ℝ := sSup (deficits d n δ)

def minimumValue (d n : ℕ) (δ : ℝ) : ℝ := sInf (values d n δ)

def base (d : ℕ) : ℝ := if d = 3 then exp (-1/2) else 1

def Threshold (d : ℕ) : Prop :=
  ∀ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n ∧ δ n ≤ 1) →
    (Tendsto (fun n => worst d n (δ n)) atTop (𝓝 0) ↔
      Tendsto (fun n => n * δ n - log n) atTop atTop) ∧
    (Tendsto (fun n => shortfall d n (δ n)) atTop (𝓝 0) ↔
      Tendsto (fun n => n * δ n) atTop atTop)

def Critical (d : ℕ) : Prop :=
  ∀ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n ∧ δ n ≤ 1) →
    ∀ t : ℝ, Tendsto (fun n => n * δ n - log n) atTop (𝓝 t) →
      Tendsto (fun n => worst d n (δ n) - target d n * exp (-t)) atTop (𝓝 0)

def MinimumLimit (d : ℕ) : Prop :=
  ∀ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n ∧ δ n ≤ 1) →
    ∀ c : ℝ, Tendsto (fun n => n * δ n) atTop (𝓝 c) →
      Tendsto (fun n => minimumValue d n (δ n)) atTop (𝓝 (base d * (1-exp (-c))))

end Noise

end

end PositivePermanents
