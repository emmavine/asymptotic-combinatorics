module

public import Mathlib

/-!
# The asymptotic number of one-factorizations of the complete graph

This file states the results with Mathlib only. It is the file to read. The proofs are in `Solution.lean`.

A one-factorization of `K_{2n}` is a partition of its edges into `2n - 1` perfect matchings. Two statements are proved,
both assuming one published theorem, written here as the hypothesis `RegularEnumeration` (Liebenau and Wormald,
J. Eur. Math. Soc. 26 (2024), Corollary 1.5, regular graphs):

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

/-- The number of labelled `d`-regular simple graphs on `N` vertices. -/
noncomputable def regCount (N d : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin N) // G.IsRegularOfDegree d}

/-- `√2 e^{1/4} (μ^μ (1-μ)^{1-μ})^{C(N,2)} C(N-1,d)^N` with `μ = d/(N-1)`. -/
noncomputable def regFormula (N d : ℕ) : ℝ :=
  let μ : ℝ := (d : ℝ) / ((N : ℝ) - 1)
  Real.sqrt 2 * Real.exp (1 / 4) * (μ ^ μ * (1 - μ) ^ (1 - μ)) ^ (N.choose 2) *
    (((N - 1).choose d : ℕ) : ℝ) ^ N

/-- **The assumed theorem** (not proved in this project). A. Liebenau and N. Wormald, *Asymptotic enumeration of graphs
by degree sequence, and the degree sequence of a random graph*, J. Eur. Math. Soc. 26 (2024), 1–40,
doi:10.4171/JEMS/1355, Corollary 1.5 (the McKay–Wormald conjecture), for regular graphs: the number of `d`-regular
graphs on `N` labelled vertices is equivalent to `regFormula N d` as `N * min d (N - d - 1) → ∞`, `N * d` even.
The corollary is stated there without a separate proof; for constant degree it follows from Theorem 1.4 of that paper
together with McKay–Wormald 1990 and 1991. -/
def RegularEnumeration : Prop :=
  ∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ N d : ℕ, Even (N * d) → d ≤ N - 1 → M ≤ N * min d (N - d - 1) →
    |(regCount N d : ℝ) / regFormula N d - 1| ≤ ε

/-- `2^{n-1} e^{n/2-2/3} (d!^2/d^d)^n`, `d = 2n-1`. -/
noncomputable def formula (n : ℕ) : ℝ :=
  2 ^ (n - 1) * Real.exp ((n : ℝ) / 2 - 2 / 3) *
    (((2 * n - 1).factorial : ℝ) ^ 2 / ((2 * n - 1 : ℕ) : ℝ) ^ (2 * n - 1)) ^ n

/-- The number of ordered one-factorizations of `K_{2n}` is equivalent to `formula n`, assuming the enumeration of
regular graphs. -/
def OrderedStatement : Prop :=
  RegularEnumeration →
    Tendsto (fun n => (numOrdered n : ℝ) / formula n) atTop (nhds 1)

/-- The same for unordered one-factorizations: the formula is divided by `(2n-1)!`. -/
def UnorderedStatement : Prop :=
  RegularEnumeration →
    Tendsto (fun n => (numUnordered n : ℝ) / (formula n / (2 * n - 1).factorial)) atTop (nhds 1)

/-- The asymptotic formula for ordered one-factorizations. -/
theorem orderedStatement : OrderedStatement := by
  sorry

/-- The asymptotic formula for unordered one-factorizations. -/
theorem unorderedStatement : UnorderedStatement := by
  sorry

end Statement
