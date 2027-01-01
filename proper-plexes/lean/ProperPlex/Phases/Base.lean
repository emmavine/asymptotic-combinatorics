module

public import ProperPlex.Arithmetic.Turns
public import Mathlib.Algebra.Order.Round

/-!
# Phases, gauges, and packing

All phases are represented by real lifts in turns. The energy and all
distances use the distance to the nearest integer.
-/

@[expose] public section

noncomputable section

namespace ProperPlex

open Finset

variable {V E : Type} [Fintype V] [Fintype E] {ok : ℕ → Prop}

/-- Distance to the nearest integer, in turns. -/
def turnDist (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- Energy on all cells. -/
def energy (A : E → Finset V) (θ : V → ℝ) : ℝ :=
  ∑ e, turnDist (cellSum A θ e) ^ 2

/-- An additive group of gauge representatives, with the two
integrality properties needed for admissible degrees. -/
structure Gauges (A : E → Finset V) (ok : ℕ → Prop) where
  mem : (V → ℝ) → Prop
  zero : mem 0
  add : ∀ {γ δ}, mem γ → mem δ → mem (γ + δ)
  neg : ∀ {γ}, mem γ → mem (-γ)
  cell : ∀ {γ}, mem γ → ∀ e, Turns (cellSum A γ e) 0
  total : ∀ {γ}, mem γ → ∀ k : ℕ, ok k → Turns ((k : ℝ) * ∑ v, γ v) 0

theorem Gauges.sub {A : E → Finset V} (Γ : Gauges A ok) {γ δ : V → ℝ}
    (hγ : Γ.mem γ) (hδ : Γ.mem δ) : Γ.mem (γ - δ) := by
  rw [sub_eq_add_neg]
  exact Γ.add hγ (Γ.neg hδ)

/-- Distance to a gauge controlled by the phase energy. -/
def Close (C : ℝ) (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok) (θ : V → ℝ) : Prop :=
  ∃ γ, Γ.mem γ ∧ (n : ℝ) * (∑ v, turnDist (θ v - γ v) ^ 2) ≤ C * energy A θ

/-- Every ordered difference of distinct members fails the closeness bound. -/
def Separated (C : ℝ) (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok)
    {I : Type} (θ : I → V → ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬Close C n A Γ (θ i - θ j)

/-- Packing at linear energy. -/
def SmallPacking (C c : ℝ) (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok) : Prop :=
  ∀ {I : Type} [Fintype I] (θ : I → V → ℝ),
    (∀ i, energy A (θ i) ≤ c * n) → Separated C n A Γ θ → Fintype.card I ≤ 2 * n

/-- Packing at logarithmically enlarged energy. -/
def LogPacking (C K D : ℝ) (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok) : Prop :=
  ∀ {I : Type} [Fintype I] (θ : I → V → ℝ),
    (∀ i, energy A (θ i) ≤ K * n * Real.log n) → Separated C n A Γ θ →
      (Fintype.card I : ℝ) ≤ Real.exp (D * (Real.log n) ^ 2)

/-- A sufficiently short lift to a gauge implies closeness at low energy. -/
def ShortClose (C c : ℝ) (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok) : Prop :=
  ∀ θ γ, Γ.mem γ → (∑ v, turnDist (θ v - γ v) ^ 2) ≤ c * n →
    energy A θ ≤ c * (n : ℝ) ^ 2 → Close C n A Γ θ

/-- Transitivity on the low-energy sublevel set. -/
def CloseTrans (C c : ℝ) (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok) : Prop :=
  ∀ θ η ξ, energy A θ ≤ c * (n : ℝ) ^ 2 → energy A η ≤ c * (n : ℝ) ^ 2 →
    energy A ξ ≤ c * (n : ℝ) ^ 2 → Close C n A Γ (θ - η) →
    Close C n A Γ (η - ξ) → Close C n A Γ (θ - ξ)

end ProperPlex

end
