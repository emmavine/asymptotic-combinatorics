module

public import Mathlib

/-!
# Uniform numbered one-factorizations and the sequential random construction: the statements to read

This file imports only Mathlib. The four `sorry` are intentional: these are the statements to be proved. They are proved
under the same names in `Sequential/Main.lean`, imported by `Solution.lean`, with the same definitions
(`Sequential/Statement.lean`).

`N = 2n`, `d = N - 1`. A numbered one-factorization of `K_N` is a list of `d` perfect matchings (the rounds) which cover
every edge once. Two laws on the lists of the first `t <= d` rounds:

* `uniformLaw`: the first `t` rounds of a uniformly random numbered one-factorization;
* `seqLaw`: choose one round at a time, uniformly among the perfect matchings disjoint from the previous rounds.
  The process may get stuck; `seqLaw` is then a sub-probability, the missing mass being the probability of failure.

`tvDist` is half the sum of `|uniformLaw - seqLaw|` over the lists of `t` matchings; the mass of the failure is not
counted in it, and `TheoremSurvival` says that this mass tends to zero. `relEnt` is the relative entropy and
`blockSize N` is the integer part of `N^(1/200)`.

These statements are the input (Theorem 1.1) of the article *Limit theorems for uniformly random one-factorizations of
the complete graph*. The theorems of that article are not formalized.
-/

@[expose] public section

namespace Sequential

open Filter Finset
open scoped Topology

/-- A perfect matching of the complete graph, as the involution which exchanges the two ends of every edge. -/
def IsMatching {N : ℕ} (σ : Equiv.Perm (Fin N)) : Prop := (∀ v, σ v ≠ v) ∧ ∀ v, σ (σ v) = v

/-- `t` pairwise disjoint perfect matchings, in order. -/
def IsSchedule {N t : ℕ} (σ : Fin t → Equiv.Perm (Fin N)) : Prop :=
  (∀ i, IsMatching (σ i)) ∧ ∀ i j, i ≠ j → ∀ v, σ i v ≠ σ j v

/-- A numbered one-factorization of `K_N`: `N - 1` perfect matchings such that every pair of distinct vertices is matched
by exactly one of them. -/
def IsOneFactorization {N : ℕ} (F : Fin (N - 1) → Equiv.Perm (Fin N)) : Prop :=
  (∀ i, IsMatching (F i)) ∧ ∀ u v : Fin N, u ≠ v → ∃! i, F i u = v

/-- The law of the first `t` rounds of a uniformly random numbered one-factorization (for `t ≤ N - 1`). -/
noncomputable def uniformLaw (N t : ℕ) (σ : Fin t → Equiv.Perm (Fin N)) : ℝ :=
  (Nat.card {F : Fin (N - 1) → Equiv.Perm (Fin N) //
      IsOneFactorization F ∧ ∀ i : Fin t, ∃ j : Fin (N - 1), (j : ℕ) = i ∧ F j = σ i} : ℝ) /
    Nat.card {F : Fin (N - 1) → Equiv.Perm (Fin N) // IsOneFactorization F}

/-- The number of perfect matchings disjoint from the rounds before round `i`. -/
noncomputable def available {N t : ℕ} (σ : Fin t → Equiv.Perm (Fin N)) (i : Fin t) : ℕ :=
  Nat.card {τ : Equiv.Perm (Fin N) // IsMatching τ ∧ ∀ j < i, ∀ v, τ v ≠ σ j v}

open scoped Classical in
/-- The probability that the sequential construction produces the rounds `σ`. -/
noncomputable def seqLaw (N t : ℕ) (σ : Fin t → Equiv.Perm (Fin N)) : ℝ :=
  if IsSchedule σ then ∏ i, (available σ i : ℝ)⁻¹ else 0

/-- Total variation distance between the two laws of the first `t` rounds. -/
noncomputable def tvDist (N t : ℕ) : ℝ :=
  (1 / 2) * ∑ σ : Fin t → Equiv.Perm (Fin N), |uniformLaw N t σ - seqLaw N t σ|

/-- Relative entropy of the uniform law of the first `t` rounds with respect to the sequential one. -/
noncomputable def relEnt (N t : ℕ) : ℝ :=
  ∑ σ : Fin t → Equiv.Perm (Fin N), uniformLaw N t σ * Real.log (uniformLaw N t σ / seqLaw N t σ)

/-- `b = ⌊N^(1/200)⌋`. -/
noncomputable def blockSize (N : ℕ) : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 200)⌋₊

/-- The relative entropy of the first `d - b` rounds tends to zero. -/
def TheoremEntropy : Prop :=
  Tendsto (fun n => relEnt (2 * n) (2 * n - 1 - blockSize (2 * n))) atTop (𝓝 0)

/-- Total variation: all but the last `h` rounds, for every `h ≥ b`. -/
def TheoremTV : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, t + blockSize (2 * n) ≤ 2 * n - 1 → tvDist (2 * n) t ≤ ε

/-- Total variation: the first `κ N` rounds, `κ < 1` fixed. -/
def TheoremTVLinear : Prop :=
  ∀ κ < (1 : ℝ), ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, (t : ℝ) ≤ κ * (2 * n : ℕ) → tvDist (2 * n) t ≤ ε

/-- The sequential construction survives these rounds with probability `1 - o(1)`. -/
def TheoremSurvival : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, t + blockSize (2 * n) ≤ 2 * n - 1 →
    1 - ε ≤ ∑ σ : Fin t → Equiv.Perm (Fin (2 * n)), seqLaw (2 * n) t σ

/-- The relative entropy of the first `d - b` rounds tends to zero. -/
theorem theoremEntropy : TheoremEntropy := by
  sorry

/-- Total variation, all but the last `h >= b` rounds. -/
theorem theoremTV : TheoremTV := by
  sorry

/-- Total variation, the first `kappa N` rounds, `kappa < 1`. -/
theorem theoremTVLinear : TheoremTVLinear := by
  sorry

/-- The sequential construction survives these rounds. -/
theorem theoremSurvival : TheoremSurvival := by
  sorry

end Sequential
