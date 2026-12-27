module

public import LatinSeq.Statement
public import HamiltonDecompositions.Statement

/-!
# Statement: Hamiltonian decompositions of the complete bipartite graph `K_{n,n}`

This file uses Mathlib and two definitions: `LatinSeq.IsLatinSquare`, `LatinSeq.numLatin` (Latin squares as lists
of `n` permutations, the rows) and `HamiltonDecompositions.IsHamiltonCycle` (a connected graph in which every
vertex has exactly two neighbours). It is the file to read.

Two rows `σ`, `τ` of a Latin square (column `c` contains the symbols `σ c`, `τ c`) form a *Hamiltonian pair* if the permutation
`σ⁻¹ * τ` of the columns is a single cycle of length `n`.

* **Theorem A.** `⌊n/2⌋` given disjoint pairs of rows of a uniformly random Latin square of order `n` are all Hamiltonian with
  probability `(1 + o(1)) (e/n)^⌊n/2⌋`, uniformly in the given pairs.
* **Corollary B.** The number of Hamiltonian decompositions of `K_{n,n}` (sets of `⌊n/2⌋` Hamilton cycles without common edge) is
  equivalent to `L_n / ⌊n/2⌋! (e/(2n))^⌊n/2⌋`, where `L_n` is the number of Latin squares.

This file only states. A `def Theorem... : Prop` is NOT a proof: the proofs are in the other files.
-/

@[expose] public section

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

end HamBip
