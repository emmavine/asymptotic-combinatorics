module

public import IndepGray.Statement

/-!
# The parity condition is sufficient for some classes of large graphs: the statements

The notions `indepGraph`, `indepPoly`, `CycleCriterion`, `PathCriterion` are those of `IndepGray/Statement.lean`.

* `BipartiteStatement` : large bipartite graphs of bounded degree;
* `MatchingStatement` : matchings (line graphs) of graphs of bounded degree with many edges;
* `DegreeStatement d` : large graphs of maximum degree at most `d`;
* `PartStatement`, `PairStatement` : the general form, with a set `R` removed (`PartGap` is its spectral gap hypothesis);
-/

@[expose] public section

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

end IndepPos
