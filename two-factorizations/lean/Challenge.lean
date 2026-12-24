module

public import Mathlib

/-!
# The asymptotic number of two-factorizations of the complete graph: the statement to read

This file imports only Mathlib. A *2-factor* of a graph is a spanning subgraph in which every vertex has degree two. An
*ordered two-factorization* of `K_{2n+1}` is a family of `n` numbered 2-factors such that every pair of distinct vertices
is an edge of exactly one of them. The vertices are labelled.

The theorem at the end is the statement to be proved; its `sorry` is intentional. It is proved under the same name in
`TwoFactorizations/Main.lean`, imported by `Solution.lean`, with the same definitions
(`TwoFactorizations/Statement.lean`). No rate of convergence and no explicit threshold is stated.
-/

@[expose] public section

namespace TwoFactorizations

open Filter

/-- A 2-factor: a graph on `V` in which every vertex has exactly two neighbours. -/
def IsTwoFactor {V : Type*} (F : SimpleGraph V) : Prop := ∀ v, (F.neighborSet v).ncard = 2

/-- The number of 2-factors of the complete graph on `N` labelled vertices. -/
noncomputable def numTwoFactors (N : ℕ) : ℕ :=
  Nat.card {F : SimpleGraph (Fin N) // IsTwoFactor F}

/-- An ordered two-factorization of `K_{2n+1}`: `n` numbered 2-factors such that every pair of distinct vertices
is an edge of exactly one of them. -/
def IsTwoFactorization {n : ℕ} (F : Fin n → SimpleGraph (Fin (2 * n + 1))) : Prop :=
  (∀ i, IsTwoFactor (F i)) ∧ ∀ u v, u ≠ v → ∃! i, (F i).Adj u v

/-- The number of ordered two-factorizations of `K_{2n+1}`. -/
noncomputable def numTwoFactorizations (n : ℕ) : ℕ :=
  Nat.card {F : Fin n → SimpleGraph (Fin (2 * n + 1)) // IsTwoFactorization F}

/-- `e^(-5/12) (2 N₂(2n+1))^n (n!/n^n)^(2n+1)`. -/
noncomputable def mainTerm (n : ℕ) : ℝ :=
  Real.exp (-(5 / 12)) * (2 * (numTwoFactors (2 * n + 1) : ℝ)) ^ n *
    ((n.factorial : ℝ) / (n : ℝ) ^ n) ^ (2 * n + 1)

/-- `e^(-35/48) 2^n ((2n+1)/π)^(n/2) e^(-3n/4) ((2n)!)^n (n!/n^n)^(2n+1)`. -/
noncomputable def explicitTerm (n : ℕ) : ℝ :=
  Real.exp (-(35 / 48)) * 2 ^ n * ((2 * n + 1 : ℝ) / Real.pi) ^ ((n : ℝ) / 2) * Real.exp (-(3 * n / 4)) *
    ((2 * n).factorial : ℝ) ^ n * ((n.factorial : ℝ) / (n : ℝ) ^ n) ^ (2 * n + 1)

/-- **The statement to be proved**: the number of ordered two-factorizations of `K_{2n+1}` is equivalent to
`mainTerm n` and to `explicitTerm n`. -/
def MainTheorem : Prop :=
  Tendsto (fun n => (numTwoFactorizations n : ℝ) / mainTerm n) atTop (nhds 1) ∧
    Tendsto (fun n => (numTwoFactorizations n : ℝ) / explicitTerm n) atTop (nhds 1)

/-- The number of ordered two-factorizations of `K_{2n+1}` is equivalent to `mainTerm n` and to
`explicitTerm n`. -/
theorem mainTheorem : MainTheorem := by
  sorry

end TwoFactorizations
