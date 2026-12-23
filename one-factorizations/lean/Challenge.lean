module

public import Mathlib

/-!
# The asymptotic number of one-factorizations of the complete graph

This file states the results with Mathlib only. It is the file to read. The proofs are in `Solution.lean`.

A one-factorization of `K_{2n}` is a partition of its edges into `2n - 1` perfect matchings. Two statements are proved,
without any hypothesis:

* `orderedStatement`: with numbered matchings, the number is equivalent to
  `2^(n-1) e^(n/2 - 2/3) ((2n-1)!^2 / (2n-1)^(2n-1))^n`;
* `unorderedStatement`: without numbering, it is equivalent to the same expression divided by `(2n-1)!`.

No rate of convergence and no explicit threshold is stated.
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

/-- The asymptotic formula for ordered one-factorizations. -/
theorem orderedStatement : OrderedStatement := by
  sorry

/-- The asymptotic formula for unordered one-factorizations. -/
theorem unorderedStatement : UnorderedStatement := by
  sorry

end Statement
