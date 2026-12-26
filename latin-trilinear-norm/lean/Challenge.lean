module

public import Mathlib

/-!
# Random Latin squares and one-factorizations: the statements to read

This file imports only Mathlib. The ten `sorry` are intentional: these are the statements to be proved. They are proved
under the same names in the folders `Discrepancy/`, `Spectre/`, `DiscrepancyKN/` and `SpectreKN/`, imported by
`Solution.lean`, with the same definitions.

* A Latin square of order `n` is a list of `n` permutations (its rows) such that every symbol occurs exactly once in every
  column. A *box* is given by a set of rows, a set of columns and a set of symbols.
* A numbered one-factorization of `K_N` is a list of `N - 1` perfect matchings (its rounds), each given as an involution
  without fixed points, which cover every edge once.

The question on the discrepancy of Latin squares is a conjecture of Linial and Luria, *Discrepancy of high-dimensional
permutations*, arXiv:1512.04123.
-/

@[expose] public section

namespace LatinSeq

/-- A Latin square of order `n`: `n` permutations (the rows) such that every symbol `s` occurs in every column `c`
exactly once. -/
def IsLatinSquare {n : ℕ} (F : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ c s : Fin n, ∃! i, F i c = s

end LatinSeq

namespace Intercalates

open Filter Finset
open scoped Topology

open scoped Classical in
/-- All Latin squares of order `n`. -/
noncomputable def latinSquares (n : ℕ) : Finset (Fin n → Equiv.Perm (Fin n)) :=
  univ.filter LatinSeq.IsLatinSquare

open scoped Classical in
/-- The probability of an event under the uniform law on the Latin squares of order `n`. -/
noncomputable def prob (n : ℕ) (P : (Fin n → Equiv.Perm (Fin n)) → Prop) : ℝ :=
  ((latinSquares n).filter P).card / (latinSquares n).card

end Intercalates

namespace Sequential

/-- A perfect matching of the complete graph, as the involution which exchanges the two ends of every edge. -/
def IsMatching {N : ℕ} (σ : Equiv.Perm (Fin N)) : Prop := (∀ v, σ v ≠ v) ∧ ∀ v, σ (σ v) = v

/-- A numbered one-factorization of `K_N`: `N - 1` perfect matchings such that every pair of distinct vertices is matched
by exactly one of them. -/
def IsOneFactorization {N : ℕ} (F : Fin (N - 1) → Equiv.Perm (Fin N)) : Prop :=
  (∀ i, IsMatching (F i)) ∧ ∀ u v : Fin N, u ≠ v → ∃! i, F i u = v

end Sequential

namespace Discrepancy

open Filter Finset
open scoped Topology

variable {n : ℕ}

/-- `L(X, Y, Z)`: the number of cells in a row of `X` and a column of `Y` whose symbol lies in `Z`. -/
def numEntries (F : Fin n → Equiv.Perm (Fin n)) (X Y Z : Finset (Fin n)) : ℕ :=
  ((X ×ˢ Y).filter fun p => F p.1 p.2 ∈ Z).card

/-- `|L(X,Y,Z) - |X||Y||Z|/n| ≤ A √(|X||Y||Z|)` for all `X, Y, Z`. -/
def LowDiscrepancy (A : ℝ) (F : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ X Y Z : Finset (Fin n),
    |(numEntries F X Y Z : ℝ) - (X.card : ℝ) * Y.card * Z.card / n| ≤ A * Real.sqrt ((X.card : ℝ) * Y.card * Z.card)

/-- Every empty box has volume at most `A² n²`. -/
def SmallEmptyBoxes (A : ℝ) (F : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ X Y Z : Finset (Fin n), numEntries F X Y Z = 0 → (X.card : ℝ) * Y.card * Z.card ≤ A ^ 2 * (n : ℝ) ^ 2

/-- **Theorem.** With probability `1 - o(1)` a uniform Latin square has low discrepancy. -/
def TheoremDiscrepancy : Prop :=
  ∃ A > (0 : ℝ), Tendsto (fun n : ℕ => Intercalates.prob n (LowDiscrepancy A)) atTop (𝓝 1)

/-- **Corollary.** With probability `1 - o(1)` every empty box has volume `O(n²)`. -/
def TheoremEmptyBoxes : Prop :=
  ∃ A > (0 : ℝ), Tendsto (fun n : ℕ => Intercalates.prob n (SmallEmptyBoxes A)) atTop (𝓝 1)

/-- **Conjecture 1.1 for Latin squares**, for all large `n`. -/
def TheoremExistence : Prop :=
  ∃ A > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ F : Fin n → Equiv.Perm (Fin n), LatinSeq.IsLatinSquare F ∧ LowDiscrepancy A F

/-- The discrepancy of boxes (conjecture of Linial and Luria). -/
theorem theorem_discrepancy : TheoremDiscrepancy := by
  sorry

/-- Empty boxes. -/
theorem theorem_emptyBoxes : TheoremEmptyBoxes := by
  sorry

/-- Existence of a Latin square of low discrepancy. -/
theorem theorem_existence : TheoremExistence := by
  sorry

end Discrepancy

namespace Spectre

open Filter Finset
open scoped Topology

variable {n : ℕ}

/-- The Euclidean norm. -/
noncomputable def norm2 (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- `∑_{(r,c,s) ∈ L} x_r y_c z_s - (∑ x)(∑ y)(∑ z) / n`. -/
noncomputable def tri (F : Fin n → Equiv.Perm (Fin n)) (x y z : Fin n → ℝ) : ℝ :=
  ∑ r, ∑ c, x r * y c * z (F r c) - (∑ r, x r) * (∑ c, y c) * (∑ s, z s) / n

/-- **The trilinear bound.** With probability `1 - o(1)`, `|Λ_L(x, y, z)| ≤ C ‖x‖ ‖y‖ ‖z‖` for all `x, y, z` at once. -/
def TheoremTrilinear : Prop :=
  ∃ C : ℝ, Tendsto (fun n : ℕ => Intercalates.prob n fun F => ∀ x y z : Fin n → ℝ,
    |tri F x y z| ≤ C * (norm2 x * norm2 y * norm2 z)) atTop (𝓝 1)

/-- The matrix `∑_{r ∈ X} M_r` (columns by symbols) applied to `y`. -/
def section_ (F : Fin n → Equiv.Perm (Fin n)) (X : Finset (Fin n)) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun c => ∑ r ∈ X, y (F r c)

/-- **Unions of rows** (upper bound). With probability `1 - o(1)`, for every set `X` of rows, the matrix `∑_{r ∈ X} M_r` has
norm at most `C √|X|` on the vectors of sum zero. -/
def TheoremSections : Prop :=
  ∃ C : ℝ, Tendsto (fun n : ℕ => Intercalates.prob n fun F => ∀ (X : Finset (Fin n)) (y : Fin n → ℝ), ∑ s, y s = 0 →
    norm2 (section_ F X y) ≤ C * Real.sqrt X.card * norm2 y) atTop (𝓝 1)

/-- The trilinear bound. -/
theorem theoremTrilinear : TheoremTrilinear := by
  sorry

/-- Unions of rows. -/
theorem theoremSections : TheoremSections := by
  sorry

end Spectre

namespace DiscrepancyKN

open Finset Filter Topology Sequential

variable {N : ℕ}

def numPairs (F : Fin (N - 1) → Equiv.Perm (Fin N)) (X : Finset (Fin (N - 1))) (Y Z : Finset (Fin N)) : ℕ :=
  ((X ×ˢ Y).filter fun p => F p.1 p.2 ∈ Z).card

/-- All boxes have the discrepancy of a random set, up to the constant `A`. -/
def LowDiscrepancy (A : ℝ) (F : Fin (N - 1) → Equiv.Perm (Fin N)) : Prop :=
  ∀ (X : Finset (Fin (N - 1))) (Y Z : Finset (Fin N)),
    |(numPairs F X Y Z : ℝ) - (X.card : ℝ) * Y.card * Z.card / N| ≤
      A * Real.sqrt ((X.card : ℝ) * Y.card * Z.card)

/-- Every empty box has volume at most `A² N²`. -/
def SmallEmptyBoxes (A : ℝ) (F : Fin (N - 1) → Equiv.Perm (Fin N)) : Prop :=
  ∀ (X : Finset (Fin (N - 1))) (Y Z : Finset (Fin N)), numPairs F X Y Z = 0 →
    (X.card : ℝ) * Y.card * Z.card ≤ A ^ 2 * (N : ℝ) ^ 2

open Classical in
/-- The numbered one-factorizations of `K_N`. -/
noncomputable def factorizations (N : ℕ) : Finset (Fin (N - 1) → Equiv.Perm (Fin N)) :=
  univ.filter IsOneFactorization

open Classical in
/-- The probability of `P` for a uniformly random numbered one-factorization of `K_N`. -/
noncomputable def prob (N : ℕ) (P : (Fin (N - 1) → Equiv.Perm (Fin N)) → Prop) : ℝ :=
  ((factorizations N).filter P).card / (factorizations N).card

/-- **Theorem.** -/
def TheoremDiscrepancy : Prop :=
  ∃ A > (0 : ℝ), Tendsto (fun n => prob (2 * n) (LowDiscrepancy A)) atTop (𝓝 1)

def TheoremEmptyBoxes : Prop :=
  ∃ A > (0 : ℝ), Tendsto (fun n => prob (2 * n) (SmallEmptyBoxes A)) atTop (𝓝 1)

def TheoremExistence : Prop :=
  ∃ A > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ F : Fin (2 * n - 1) → Equiv.Perm (Fin (2 * n)),
    IsOneFactorization F ∧ LowDiscrepancy A F

/-- The discrepancy of boxes. -/
theorem theorem_discrepancy : TheoremDiscrepancy := by
  sorry

/-- Empty boxes. -/
theorem theorem_emptyBoxes : TheoremEmptyBoxes := by
  sorry

/-- Existence of a one-factorization of low discrepancy. -/
theorem theorem_existence : TheoremExistence := by
  sorry

end DiscrepancyKN

namespace SpectreKN

open Filter Finset DiscrepancyKN
open scoped Topology

variable {N : ℕ}

/-- The Euclidean norm. -/
noncomputable def norm2 {m : ℕ} (x : Fin m → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- `∑_i x_i ∑_v y_v z_{F_i v} - (∑ x)(∑ y)(∑ z) / N`. -/
noncomputable def tri (F : Fin (N - 1) → Equiv.Perm (Fin N)) (x : Fin (N - 1) → ℝ) (y z : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ v, x i * y v * z (F i v) - (∑ i, x i) * (∑ v, y v) * (∑ w, z w) / N

/-- **The trilinear bound.** With probability `1 - o(1)`, `|Λ_F(x, y, z)| ≤ C ‖x‖ ‖y‖ ‖z‖` for all `x, y, z` at once. -/
def TheoremTrilinear : Prop :=
  ∃ C : ℝ, Tendsto (fun n : ℕ => prob (2 * n) fun F => ∀ (x : Fin (2 * n - 1) → ℝ) (y z : Fin (2 * n) → ℝ),
    |tri F x y z| ≤ C * (norm2 x * norm2 y * norm2 z)) atTop (𝓝 1)

/-- The matrix `∑_{i ∈ X} M_i` of a union of rounds applied to `y`. -/
def section_ (F : Fin (N - 1) → Equiv.Perm (Fin N)) (X : Finset (Fin (N - 1))) (y : Fin N → ℝ) : Fin N → ℝ :=
  fun v => ∑ i ∈ X, y (F i v)

/-- **Corollary.** With probability `1 - o(1)`, for every set `X` of rounds, the union of the matchings of `X` has norm at
most `C √|X|` on the vectors of sum zero. -/
def TheoremSections : Prop :=
  ∃ C : ℝ, Tendsto (fun n : ℕ => prob (2 * n) fun F => ∀ (X : Finset (Fin (2 * n - 1))) (y : Fin (2 * n) → ℝ),
    ∑ v, y v = 0 → norm2 (section_ F X y) ≤ C * Real.sqrt X.card * norm2 y) atTop (𝓝 1)

/-- The trilinear bound. -/
theorem trilinear : TheoremTrilinear := by
  sorry

/-- Unions of rounds. -/
theorem sections : TheoremSections := by
  sorry

end SpectreKN
