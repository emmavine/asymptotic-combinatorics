module

public import Mathlib

@[expose] public section

/-! A uniform obstruction for unit phases on ordered blocks. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- Tuples of vertices indexed by the slots of a block. -/
abbrev Word (d n : ℕ) := Fin d → Fin n

/-- A probability distribution with sampling without replacement in every
proper set of slots. No condition on the conditional law of the last entry. -/
structure DistinctLaw {d n : ℕ} (q : Word d n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ q x
  total : ∑ x, q x = 1
  support : ∀ x, ¬ Function.Injective x → q x = 0
  marginal : ∀ (r : ℕ), r < d → ∀ e : Fin r ↪ Fin d, ∀ y : Word r n,
    Function.Injective y →
      ∑ x ∈ univ.filter (fun x : Word d n => x ∘ e = y), q x =
        1 / (n.descFactorial r : ℝ)

/-- Many phases cannot all have small means, small overlaps, squares of
almost constant phase and product error of arbitrarily small order 1/n. -/
def PhaseGap (d : ℕ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, d ≤ N ∧
  ∀ n ≥ N, n % d = 2 → ∀ q : Word d n → ℝ, DistinctLaw q →
  ∀ J : ℕ, (1-η) * n ≤ (J : ℝ) → (J : ℝ) ≤ (1+η) * n →
  ∀ φ : Fin J → Fin n → ℂ,
    (∀ i x, ‖φ i x‖ = 1) →
    (∀ i, ‖∑ x, φ i x‖ ≤ η * n) →
    (∀ i j, i ≠ j → ‖∑ x, conj (φ i x) * φ j x‖ ≤ η * n) →
    (∀ i, (1-η) * n ≤ ‖∑ x, (φ i x)^2‖) →
    (∀ i, (n : ℝ) * (∑ x, q x * ‖(∏ l, φ i (x l)) - 1‖^2) ≤ η) → False

end

end SteinerMatchings
