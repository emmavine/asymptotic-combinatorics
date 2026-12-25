module

public import Mathlib

/-!
# Definitions and statements

`indepGraph H` is the graph whose vertices are the independent sets of the finite graph `H`,
two of them being adjacent when they differ in exactly one vertex.  It is bipartite (by the
parity of the size), so a Hamiltonian cycle forces `I(H; -1) = 0` and a Hamiltonian path forces
`|I(H; -1)| <= 1`, where `I(H; X) = sum_S X^|S|` is the independence polynomial.

This file only uses Mathlib. It is the same as `Challenge.lean` without the theorems.
-/

@[expose] public section

open Polynomial

namespace IndepGray

section Definitions

variable {V : Type*}

/-- The independent sets of `H`, as finite sets of vertices. -/
abbrev IndepSet (H : SimpleGraph V) : Type _ := {S : Finset V // H.IsIndepSet (S : Set V)}

/-- The graph of independent sets: one vertex is added or removed at a time. -/
def indepGraph [DecidableEq V] (H : SimpleGraph V) : SimpleGraph (IndepSet H) where
  Adj S T := (symmDiff S.1 T.1).card = 1
  symm := ⟨fun S T h => by rwa [symmDiff_comm]⟩
  loopless := ⟨fun S h => by simp at h⟩

/-- The independence polynomial `∑_S X^|S|`. -/
noncomputable def indepPoly [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : ℤ[X] :=
  ∑ S : IndepSet H, X ^ S.1.card

/-- There is a closed walk which is a cycle through all vertices. -/
def HasHamiltonianCycle {W : Type*} [DecidableEq W] (G : SimpleGraph W) : Prop :=
  ∃ (a : W) (p : G.Walk a a), p.IsHamiltonianCycle

/-- There is a walk visiting every vertex exactly once. -/
def HasHamiltonianPath {W : Type*} [DecidableEq W] (G : SimpleGraph W) : Prop :=
  ∃ (a b : W) (p : G.Walk a b), p.IsHamiltonian

/-- The parity criterion for cycles, for one graph `H`. -/
def CycleCriterion [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  HasHamiltonianCycle (indepGraph H) ↔ (indepPoly H).eval (-1) = 0

/-- The parity criterion for paths, for one graph `H`. -/
def PathCriterion [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  HasHamiltonianPath (indepGraph H) ↔ |(indepPoly H).eval (-1)| ≤ 1

end Definitions

open Classical in
/-- **Main statement.** An infinite family of counterexamples of maximum degree at most 38. -/
def MainStatement : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V),
    Fintype.card V = 59 * m + 5 ∧ H.Connected ∧ H.maxDegree ≤ 38 ∧
    (indepPoly H).eval (-1) = 0 ∧
    ¬ HasHamiltonianCycle (indepGraph H) ∧ ¬ HasHamiltonianPath (indepGraph H)

open Classical in
/-- Consequence: both parity criteria fail for arbitrarily large graphs of maximum degree at
most 38, hence "for all sufficiently large graphs" does not help. -/
def CriterionFails : Prop :=
  ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V),
    N ≤ Fintype.card V ∧ H.maxDegree ≤ 38 ∧ ¬ CycleCriterion H ∧ ¬ PathCriterion H

end IndepGray
