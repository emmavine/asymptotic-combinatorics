module

public import Mathlib

@[expose] public section

/-!
# Statement: uniform Latin squares and the row by row random construction

This file uses Mathlib only. It is the file to read.

A row is a permutation of `Fin n` (column `c` contains the symbol `σ c`), that is, a perfect matching of the complete
bipartite graph `K_{n,n}`. A Latin square of order `n` is a list of `n` rows such that every symbol occurs exactly once
in every column: a one-factorization of `K_{n,n}` with numbered matchings. Two laws on the lists of the first `t` rows:

* `uniformLaw`: the first `t` rows of a uniformly random Latin square;
* `seqLaw`: choose one row at a time, uniformly among the permutations which agree nowhere with the previous rows.
  For `t ≤ n` the process never gets stuck, and `seqLaw` is a probability (proved in `Glue.lean`, `sum_seqLaw`).

`tvDist` is half the sum of `|uniformLaw - seqLaw|`, `relEnt` is the relative entropy of `uniformLaw` with respect to
`seqLaw`. The convention `log 0 = 0` hides nothing: `seqLaw` is positive wherever `uniformLaw` is
(`Main.lean`, `seqLaw_pos`). `blockSize n = ⌊n^(1/200)⌋`.

The four statements are proved in `LatinSeq/Theorem.lean`.

Origin. The statement in total variation is not new: Mira, *Counting and exact uniform generation of labeled Latin
squares*, preprint hexagon:2612.02237v1, Corollary 5.3, announces it, and for more rows (all but the last `h` rows,
`h → ∞`). We have not found there that the relative entropy tends to zero. Several steps of the proof are taken from
the same preprint; see `README.md`.
-/

namespace LatinSeq

open Filter Finset
open scoped Topology

/-- `t` rows, two of which never agree: a `t × n` Latin rectangle. -/
def IsRectangle {n t : ℕ} (σ : Fin t → Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, i ≠ j → ∀ c, σ i c ≠ σ j c

/-- A Latin square of order `n`: `n` permutations (the rows) such that every symbol `s` occurs in every column `c`
exactly once. -/
def IsLatinSquare {n : ℕ} (F : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ c s : Fin n, ∃! i, F i c = s

/-- The number of Latin squares of order `n`. -/
noncomputable def numLatin (n : ℕ) : ℕ := Nat.card {F : Fin n → Equiv.Perm (Fin n) // IsLatinSquare F}

/-- The law of the first `t` rows of a uniformly random Latin square (for `t ≤ n`). -/
noncomputable def uniformLaw (n t : ℕ) (σ : Fin t → Equiv.Perm (Fin n)) : ℝ :=
  (Nat.card {F : Fin n → Equiv.Perm (Fin n) //
      IsLatinSquare F ∧ ∀ i : Fin t, ∃ j : Fin n, (j : ℕ) = i ∧ F j = σ i} : ℝ) / numLatin n

/-- The number of permutations which agree nowhere with the rows before row `i`. -/
noncomputable def available {n t : ℕ} (σ : Fin t → Equiv.Perm (Fin n)) (i : Fin t) : ℕ :=
  Nat.card {τ : Equiv.Perm (Fin n) // ∀ j < i, ∀ c, τ c ≠ σ j c}

open scoped Classical in
/-- The probability that the row by row construction produces the rows `σ`. -/
noncomputable def seqLaw (n t : ℕ) (σ : Fin t → Equiv.Perm (Fin n)) : ℝ :=
  if IsRectangle σ then ∏ i, (available σ i : ℝ)⁻¹ else 0

/-- Total variation distance between the two laws of the first `t` rows. -/
noncomputable def tvDist (n t : ℕ) : ℝ :=
  (1 / 2) * ∑ σ : Fin t → Equiv.Perm (Fin n), |uniformLaw n t σ - seqLaw n t σ|

/-- Relative entropy of the uniform law of the first `t` rows with respect to the sequential one. -/
noncomputable def relEnt (n t : ℕ) : ℝ :=
  ∑ σ : Fin t → Equiv.Perm (Fin n), uniformLaw n t σ * Real.log (uniformLaw n t σ / seqLaw n t σ)

/-- `b = ⌊n^(1/200)⌋`. -/
noncomputable def blockSize (n : ℕ) : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / 200)⌋₊

/-- Relative entropy: all but the last `h` rows, for every `h ≥ b`. -/
def TheoremEntropy : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, t + blockSize n ≤ n → relEnt n t ≤ ε

/-- Relative entropy: the first `κ n` rows, `κ < 1` fixed. -/
def TheoremEntropyLinear : Prop :=
  ∀ κ < (1 : ℝ), ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, (t : ℝ) ≤ κ * n → relEnt n t ≤ ε

/-- Total variation: all but the last `h` rows, for every `h ≥ b`. -/
def TheoremTV : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, t + blockSize n ≤ n → tvDist n t ≤ ε

/-- Total variation: the first `κ n` rows, `κ < 1` fixed. -/
def TheoremTVLinear : Prop :=
  ∀ κ < (1 : ℝ), ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, (t : ℝ) ≤ κ * n → tvDist n t ≤ ε

end LatinSeq
