module

public import Mathlib

/-!
# The statement, with Mathlib only

One-factorizations of `K_{2n}` as families of `SimpleGraph`s, and the asymptotic formula. Nothing of the project is imported. The same definitions are written out in `Challenge.lean`.
-/

@[expose] public section

namespace Statement

open SimpleGraph Filter
open scoped Classical

/-- A graph which is a perfect matching: every vertex has exactly one neighbour. -/
def IsPerfectMatchingGraph {V : Type*} (M : SimpleGraph V) : Prop := ∀ v, ∃! w, M.Adj v w

/-- Unordered one-factorizations of `K_{2n}`: sets of perfect matchings such that every edge of the complete graph
belongs to exactly one of them. -/
noncomputable def numUnordered (n : ℕ) : ℕ :=
  Nat.card {S : Finset (SimpleGraph (Fin (2 * n))) //
    (∀ M ∈ S, IsPerfectMatchingGraph M) ∧
      ∀ u v : Fin (2 * n), (completeGraph (Fin (2 * n))).Adj u v → ∃! M, M ∈ S ∧ M.Adj u v}

/-- Ordered one-factorizations: the `2n - 1` matchings are numbered. -/
noncomputable def numOrdered (n : ℕ) : ℕ :=
  Nat.card {F : Fin (2 * n - 1) → SimpleGraph (Fin (2 * n)) //
    (∀ i, IsPerfectMatchingGraph (F i)) ∧
      ∀ u v : Fin (2 * n), (completeGraph (Fin (2 * n))).Adj u v → ∃! i, (F i).Adj u v}

/-- `2^{n-1} e^{n/2-2/3} (d!^2/d^d)^n`, `d = 2n-1`. -/
noncomputable def formula (n : ℕ) : ℝ :=
  2 ^ (n - 1) * Real.exp ((n : ℝ) / 2 - 2 / 3) *
    (((2 * n - 1).factorial : ℝ) ^ 2 / ((2 * n - 1 : ℕ) : ℝ) ^ (2 * n - 1)) ^ n

/-- The number of ordered one-factorizations of `K_{2n}` is equivalent to `formula n`. -/
def OrderedStatement : Prop :=
  Tendsto (fun n => (numOrdered n : ℝ) / formula n) atTop (nhds 1)

/-- The same for unordered one-factorizations: the formula is divided by `(2n-1)!`. -/
def UnorderedStatement : Prop :=
  Tendsto (fun n => (numUnordered n : ℝ) / (formula n / (2 * n - 1).factorial)) atTop (nhds 1)

end Statement
