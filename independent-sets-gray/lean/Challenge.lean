module

public import Mathlib

/-!
# Gray codes for independent sets: the statements

This file states the results with Mathlib only. It is the file to read. The proofs are in `Solution.lean`.

`indepGraph H` is the graph whose vertices are the independent sets of the finite graph `H`,
two of them being adjacent when they differ in exactly one vertex.  It is bipartite (by the
parity of the size), so a Hamiltonian cycle forces `I(H; -1) = 0` and a Hamiltonian path forces
`|I(H; -1)| <= 1`, where `I(H; X) = sum_S X^|S|` is the independence polynomial.

The results: the parity condition is necessary (`path_necessary`, `cycle_necessary`), and it is not sufficient
for large connected graphs of maximum degree at most 38 (`mainStatement`, `criterionFails`).

The second part of the file (namespace `IndepPos`) states when the parity condition **is** sufficient: large bipartite
graphs of bounded degree, matchings, maximum degree at most four and at most seven, and a general form. No hypothesis is
assumed beyond those of the statements.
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

/-! ## The theorems on the counterexample -/

/-- **Necessity, paths.** -/
theorem path_necessary {V : Type*} [DecidableEq V] {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    (h : HasHamiltonianPath (indepGraph H)) : |(indepPoly H).eval (-1)| ≤ 1 := by sorry

/-- **Necessity, cycles.** -/
theorem cycle_necessary {V : Type*} [DecidableEq V] {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    (h : HasHamiltonianCycle (indepGraph H)) : (indepPoly H).eval (-1) = 0 := by sorry

/-- **Main theorem.** The parity condition is not sufficient at maximum degree 38. -/
theorem mainStatement : MainStatement := by sorry

/-- Both parity criteria fail for arbitrarily large graphs of maximum degree at most 38. -/
theorem criterionFails : CriterionFails := by sorry

end IndepGray


namespace IndepPos

open Finset IndepGray

/-- Large bipartite graphs of bounded degree satisfy both parity criteria. -/
def BipartiteStatement : Prop :=
  ∀ Δ : ℕ, ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
    n₀ ≤ Fintype.card V → H.IsBipartite → H.maxDegree ≤ Δ → CycleCriterion H ∧ PathCriterion H

/-- Poincaré inequality, with constant `K`, for the graph of the independent sets of `H` disjoint from `R`
(one vertex is added or removed at a time), with the uniform measure. -/
def PartGap {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V)
    (K : ℝ) : Prop :=
  ∀ f : Finset V → ℝ, ∃ c : ℝ,
    ∑ X ∈ univ.filter (fun X : Finset V => (∀ a ∈ X, ∀ b ∈ X, ¬ H.Adj a b) ∧ Disjoint X R), (f X - c) ^ 2 ≤
      K * ∑ X ∈ univ.filter (fun X : Finset V => (∀ a ∈ X, ∀ b ∈ X, ¬ H.Adj a b) ∧ Disjoint X R),
        ∑ v ∈ X, (f X - f (X.erase v)) ^ 2

/-- **General form.** -/
def PartStatement : Prop :=
  ∀ (Δ B : ℕ) (α : ℝ), 0 < α → ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (R : Finset V), n₀ ≤ Fintype.card V → H.maxDegree ≤ Δ →
    (∀ a ∈ R, ∀ b ∈ R, ¬ H.Adj a b) → α * Fintype.card V ≤ R.card →
    PartGap H R ((Fintype.card V : ℝ) ^ B) → CycleCriterion H ∧ PathCriterion H

/-- **General form**: as `PartStatement`, but `R` only induces a graph of maximum degree at most one. -/
def PairStatement : Prop :=
  ∀ (Δ B : ℕ) (α : ℝ), 0 < α → ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (R : Finset V), n₀ ≤ Fintype.card V → H.maxDegree ≤ Δ →
    (∀ r ∈ R, (R.filter fun x => H.Adj r x).card ≤ 1) → α * Fintype.card V ≤ R.card →
    PartGap H R ((Fintype.card V : ℝ) ^ B) → CycleCriterion H ∧ PathCriterion H

/-- Matchings of graphs of bounded degree. -/
def MatchingStatement : Prop :=
  ∀ Δ : ℕ, ∃ e₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G.lineGraph.Adj], G.maxDegree ≤ Δ → e₀ ≤ G.edgeFinset.card →
      CycleCriterion G.lineGraph ∧ PathCriterion G.lineGraph

/-- Large graphs of maximum degree at most `d` satisfy both parity criteria. -/
def DegreeStatement (d : ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
    n₀ ≤ Fintype.card V → H.maxDegree ≤ d → CycleCriterion H ∧ PathCriterion H

/-! ## The theorems -/

/-- **Large bipartite graphs of bounded degree** (Theorem B (ii)). No hypothesis is assumed. -/
theorem bipartiteStatement : BipartiteStatement := by sorry

/-- **Matchings of graphs of bounded degree** (Theorem B (iii)). No hypothesis is assumed. -/
theorem matchingStatement : MatchingStatement := by sorry

/-- **Maximum degree at most four** (a special case of Theorem B (i)). No hypothesis is assumed. -/
theorem degree_four : DegreeStatement 4 := by sorry

/-- **General form** (Theorem C). No hypothesis besides those written in `PairStatement`. -/
theorem pairStatement : PairStatement := by sorry

/-- **Maximum degree at most seven** (Theorem B (i)). No hypothesis is assumed. -/
theorem degree_seven : DegreeStatement 7 := by sorry

end IndepPos
