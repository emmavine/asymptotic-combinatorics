module

public import Mathlib

/-!
# Every matching of a high-dimensional hypercube extends to a Hamiltonian cycle

This file states the result with Mathlib only. It is the file to read. The proof is in `Solution.lean`.

**Theorem.** There is an integer `n₀` such that for every `n ≥ n₀`, every matching of the hypercube `Q_n` is contained in a
Hamiltonian cycle of `Q_n`.

This is the asymptotic form of a question of Ruskey and Savage (1993), who asked it for all `n ≥ 2`. The statement gives no
value of `n₀`, so the dimensions below `n₀` are not settled by it.

The matching is arbitrary: it need not be perfect or maximal. `Subgraph.IsMatching` and `Walk.IsHamiltonianCycle` are the
notions of Mathlib.
-/

@[expose] public section

namespace RSAudit

open SimpleGraph

/-- The hypercube `Q_n`: words of `n` bits, adjacent when they differ in exactly one bit.
(`fromRel` adds `x ≠ y` and symmetrises; both are automatic here.) -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) :=
  SimpleGraph.fromRel fun x y => hammingDist x y = 1

/-- Some Hamiltonian cycle of `Q_n` uses every edge of `E`. -/
def LiesOnHamiltonianCycle (n : ℕ) (E : Set (Sym2 (Fin n → Bool))) : Prop :=
  ∃ (u : Fin n → Bool) (p : (hypercube n).Walk u u), p.IsHamiltonianCycle ∧ ∀ e ∈ E, e ∈ p.edges

/-- For all large `n`, every matching of `Q_n` extends to a Hamiltonian cycle. -/
def AsymptoticRuskeySavage : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M : (hypercube n).Subgraph, M.IsMatching →
    LiesOnHamiltonianCycle n M.edgeSet

/-- **Main theorem**: for all sufficiently large `n`, every matching of the hypercube `Q_n` is contained in a Hamiltonian
cycle of `Q_n`. -/
theorem asymptoticRuskeySavage : AsymptoticRuskeySavage := by
  sorry

end RSAudit
