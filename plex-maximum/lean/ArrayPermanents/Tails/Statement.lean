module

public import ArrayPermanents.Charges.Funds

@[expose] public section

/-! Interface for the final summation over all noncentral sectors. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings Real Bundles Multi Layers Profiles Charges
open SteinerMatchings.Budget (damp)

namespace Tails

variable {d n k j l N r p : ℕ} {w : Weights d n} {u : Bundle d n}
    {β H τ C α t η δ : ℝ}

/-- The noncentral sectors, with a choice of width independent of the final error. -/
def OffCenter (d : ℕ) (α t : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : Weights d n, ∀ u : Bundle d n, Data w u → loss w u ≤ t →
      ‖sector w n ⌊α*n⌋₊ u - weight w (lift u)‖ ≤ δ ∧
      (∀ k < n, ‖sector w k ⌊α*n⌋₊ u‖ ≤ C / Real.sqrt ((n:ℝ)^d)) ∧
      (∀ k, k+2 ≤ n → ‖sector w k ⌊α*n⌋₊ u‖ ≤ C / (n:ℝ)^d)

/-- Uniform up to the endpoint even if the height is subsequently reduced. -/
def LocalBound (d : ℕ) : Prop :=
  ∃ a t : ℝ, 0 < a ∧ 0 < t ∧ ∀ α : ℝ, 0 < α → α ≤ a → OffCenter d α t

end Tails

end

end ArrayPermanents
