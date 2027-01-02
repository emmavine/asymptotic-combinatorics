module

public import Mathlib

/-!
# Every large Latin square has a duplex

A duplex in a Latin square is a set of cells which meets each row, each column and each symbol exactly
twice. This file contains the statements, with Mathlib alone. The proofs are in `Solution.lean`, which has
the same definitions and the same two theorems.
-/

@[expose] public section

namespace LatinDuplexes

open Finset

variable {n : ℕ}

/-- An array with rows, columns and symbols in `Fin n`. The symbol in row `i` and column `j` is `L i j`. -/
abbrev Square (n : ℕ) := Fin n → Fin n → Fin n

/-- No symbol is repeated in a row, and none is repeated in a column. -/
def IsLatin (L : Square n) : Prop :=
  (∀ i, Function.Injective (L i)) ∧ ∀ j, Function.Injective fun i => L i j

/-- The set `D` has exactly two cells in each row, in each column and on each symbol. -/
def IsDuplex (L : Square n) (D : Finset (Fin n × Fin n)) : Prop :=
  (∀ i, #{c ∈ D | c.1 = i} = 2) ∧ (∀ j, #{c ∈ D | c.2 = j} = 2) ∧
    ∀ s, #{c ∈ D | L c.1 c.2 = s} = 2

/-! ## Small examples -/

/-- The addition table of the integers modulo six is a Latin square. -/
example : IsLatin (fun i j => i + j : Square 6) := by
  unfold IsLatin Function.Injective
  decide

/-- A duplex in this table. The table has no transversal. -/
example : IsDuplex (fun i j => i + j : Square 6)
    {(0, 0), (0, 1), (1, 0), (1, 1), (2, 2), (2, 3), (3, 2), (3, 3), (4, 4), (4, 5), (5, 4), (5, 5)} := by
  unfold IsDuplex
  decide

/-- Two cells in each row and in each column are not enough. Here only even symbols occur. -/
example : ¬ IsDuplex (fun i j => i + j : Square 4)
    {(0, 0), (0, 2), (1, 1), (1, 3), (2, 0), (2, 2), (3, 1), (3, 3)} := by
  unfold IsDuplex
  decide

/-- The square of order one has no duplex. -/
example : ¬ ∃ D, IsDuplex (fun _ _ => 0 : Square 1) D := by
  unfold IsDuplex
  decide

/-! ## The theorem -/

/-- **Main theorem.** There is a number `n₀` such that every Latin square of order at least `n₀` has a duplex. -/
theorem large_latin_square :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : Square n, IsLatin L → ∃ D, IsDuplex L D :=
  by sorry

/-- The same statement when the rows, the columns and the symbols form any three finite sets of the same
size, at least `n₀`. It uses none of the definitions above. -/
theorem large_latin_table :
    ∃ n₀ : ℕ, ∀ (R C S : Type) [Fintype R] [Fintype C] [Fintype S],
      n₀ ≤ Fintype.card R → Fintype.card C = Fintype.card R → Fintype.card S = Fintype.card R →
      ∀ L : R → C → S, (∀ r, Function.Bijective (L r)) → (∀ c, Function.Bijective fun r => L r c) →
        ∃ D : Set (R × C), (∀ r, {c | (r, c) ∈ D}.ncard = 2) ∧ (∀ c, {r | (r, c) ∈ D}.ncard = 2) ∧
          ∀ s, {x | x ∈ D ∧ L x.1 x.2 = s}.ncard = 2 := by sorry

end LatinDuplexes
