module

public import Mathlib

/-!
# Hamiltonian decompositions of the complete bipartite graph: the statements to read

This file imports only Mathlib. The three `sorry` are intentional: these are the statements to be proved. They are proved
under the same names in the folder `HamBip/`, imported by `Solution.lean`, with the same definitions.

Two rows of a Latin square form a *Hamiltonian pair* if the permutation of the columns which they define is a single cycle.
**Theorem A** (`TheoremPairs`): given disjoint pairs of rows of a uniformly random Latin square are all Hamiltonian with
probability `(1 + o(1)) (e/n)^⌊n/2⌋`. **Corollary B** (`TheoremDecomp`): the number of Hamiltonian decompositions of
`K_{n,n}` is equivalent to `L_n / ⌊n/2⌋! (e/(2n))^⌊n/2⌋`, where `L_n` is the number of Latin squares.
-/

@[expose] public section

namespace LatinSeq

/-- A Latin square of order `n`: `n` permutations (the rows) such that every symbol `s` occurs in every column `c`
exactly once. -/
def IsLatinSquare {n : ℕ} (F : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ c s : Fin n, ∃! i, F i c = s

/-- The number of Latin squares of order `n`. -/
noncomputable def numLatin (n : ℕ) : ℕ := Nat.card {F : Fin n → Equiv.Perm (Fin n) // IsLatinSquare F}

end LatinSeq

namespace HamiltonDecompositions

/-- A Hamilton cycle on the vertex set `V`, as a graph: connected, and every vertex has exactly two neighbours. -/
def IsHamiltonCycle {V : Type*} (C : SimpleGraph V) : Prop :=
  C.Connected ∧ ∀ v, (C.neighborSet v).ncard = 2

end HamiltonDecompositions

namespace HamBip

open Filter Finset
open scoped Topology

variable {n : ℕ}

/-- The rows `σ` and `τ` form a Hamiltonian pair: all the columns are in the same cycle of `σ⁻¹ * τ`. -/
def IsHam (σ τ : Equiv.Perm (Fin n)) : Prop := ∀ c d : Fin n, (σ⁻¹ * τ).SameCycle c d

/-- The number of Latin squares of order `n` in which the rows `p (i, 0)` and `p (i, 1)` form a Hamiltonian pair, for all
`i < ⌊n/2⌋`. -/
noncomputable def numHamPairs (n : ℕ) (p : Fin (n / 2) × Fin 2 → Fin n) : ℕ :=
  Nat.card {F : Fin n → Equiv.Perm (Fin n) // LatinSeq.IsLatinSquare F ∧ ∀ i, IsHam (F (p (i, 0))) (F (p (i, 1)))}

/-- **Theorem A.** `p` injective: the `⌊n/2⌋` pairs of rows `{p (i, 0), p (i, 1)}` are disjoint. -/
def TheoremPairs : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p : Fin (n / 2) × Fin 2 → Fin n, Function.Injective p →
    |(numHamPairs n p : ℝ) / LatinSeq.numLatin n / (Real.exp 1 / n) ^ (n / 2) - 1| ≤ ε

/-- The number of Hamiltonian decompositions of `K_{n,n}`: sets of `⌊n/2⌋` Hamilton cycles of `K_{n,n}`, no two of which have a
common edge. The vertices are labelled, the cycles are not oriented and not ordered. If `n` is even they contain all the edges; if
`n` is odd a perfect matching is left over. -/
noncomputable def numHamDecomp (n : ℕ) : ℕ :=
  Nat.card {S : Finset (SimpleGraph (Fin n ⊕ Fin n)) // S.card = n / 2 ∧
    (∀ C ∈ S, HamiltonDecompositions.IsHamiltonCycle C ∧ C ≤ completeBipartiteGraph (Fin n) (Fin n)) ∧
    (S : Set (SimpleGraph (Fin n ⊕ Fin n))).Pairwise Disjoint}

/-- **Corollary B.** -/
def TheoremDecomp : Prop :=
  Tendsto (fun n : ℕ => (numHamDecomp n : ℝ) / ((LatinSeq.numLatin n : ℝ) / (n / 2).factorial * (Real.exp 1 / (2 * n)) ^ (n / 2)))
    atTop (𝓝 1)

/-- Theorem A and Corollary B. -/
def MainTheorem : Prop := TheoremPairs ∧ TheoremDecomp

set_option backward.proofsInPublic true in
/-- The pairs `{0, 1}, {2, 3}, …`. -/
def std (n : ℕ) (q : Fin (n / 2) × Fin 2) : Fin n := ⟨2 * q.1 + q.2, by have := q.1.isLt; have := q.2.isLt; omega⟩

/-- Theorem A and Corollary B. -/
theorem mainTheorem : MainTheorem := by
  sorry

/-- The exact relation between the two numbers. -/
theorem numHamPairs_std (hn : 2 ≤ n) : numHamPairs n (std n) = 2 ^ (n / 2) * (n / 2).factorial * numHamDecomp n := by
  sorry

/-- The values for `n ≤ 5`. -/
theorem numHamDecomp_small : numHamDecomp 2 = 1 ∧ numHamDecomp 3 = 6 ∧ numHamDecomp 4 = 36 ∧ numHamDecomp 5 = 5760 := by
  sorry

end HamBip
