module

public import Intercalates.Statement

/-!
# Statement: discrepancy of a uniform Latin square (conjecture of Linial and Luria, dimension 2)

N. Linial, Z. Luria, *Discrepancy of high-dimensional permutations*, arXiv:1512.04123, typical version.

This file uses Mathlib, `LatinSeq/Statement.lean` (the definition of a Latin square) and `Intercalates/Statement.lean`
(`Intercalates.prob`, the uniform law on the Latin squares of order `n`). It is the file to read.
It only states: the proofs are in `Discrepancy/Theorem.lean`.

A Latin square of order `n` is `F : Fin n → Equiv.Perm (Fin n)` with `LatinSeq.IsLatinSquare F`: the row `i` has the
symbol `F i c` in the column `c`.
-/

@[expose] public section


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

end Discrepancy
