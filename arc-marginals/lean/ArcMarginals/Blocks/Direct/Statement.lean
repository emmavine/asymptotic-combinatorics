module

public import ArcMarginals.Blocks.Statement

@[expose] public section

/-!
# Direct arcs allowed, few passage vertices per block: statement

Notations of `Blocks/Statement.lean`. A *direct arc* joins two passage vertices inside a block: `W x y` with
`col x ≠ row x`, `row y ≠ col y` (and `row x = col y`). (Article: the criterion for direct arcs; there
`row = t`, `col = h`.)

A set `F` of direct arcs is *imposable* if it is a partial matching, its chains do not close, and the digraph of
blocks stays connected once every chain is contracted to one vertex.
-/

namespace Blocks.Direct

open Finset Filter Topology Realization Blocks

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- `x → y` is an arc of `F`. -/
def Arc (F : Finset (V × V)) (x y : V) : Prop := (x, y) ∈ F

/-- A maximal chain of `F`, from `u` to `z`; a vertex met by no arc of `F` is a chain by itself. -/
structure IsChain (F : Finset (V × V)) (u z : V) : Prop where
  start : ∀ w, ¬ Arc F w u
  stop : ∀ w, ¬ Arc F z w
  path : Relation.ReflTransGen (Arc F) u z

/-- The digraph of blocks after contraction, seen as an undirected graph: a chain from `u` to `z` is an arc
`col u → row z`. -/
def contractedGraph (row col : V → S) (F : Finset (V × V)) : SimpleGraph S :=
  SimpleGraph.fromRel fun s t => ∃ u z, IsChain F u z ∧ col u = s ∧ row z = t

/-- The sets of direct arcs which a Hamiltonian circuit can use exactly. -/
structure Imposable (row col : V → S) (F : Finset (V × V)) : Prop where
  direct : ∀ x y, Arc F x y → col x ≠ row x ∧ row y ≠ col y ∧ row x = col y
  matching : ∀ p ∈ F, ∀ q ∈ F, (p.1 = q.1 ↔ p.2 = q.2)
  acyclic : ∀ x, ¬ Relation.TransGen (Arc F) x x
  connected : (contractedGraph row col F).Preconnected

/-- The condition (NC0): a law on imposable sets whose marginals are the weights of the direct arcs. -/
def DirectCondition (row col : V → S) (W : V → V → ℝ) : Prop :=
  ∃ ν : Finset (V × V) → ℝ, (∀ F, 0 ≤ ν F) ∧ ∑ F, ν F = 1 ∧ (∀ F, ν F ≠ 0 → Imposable row col F) ∧
    ∀ x y, col x ≠ row x → row y ≠ col y → ∑ F ∈ univ.filter (fun F => (x, y) ∈ F), ν F = W x y

/-- The hypotheses: the analytic ones block by block, no empty block, at most `n ^ a'` passage vertices
entering each block. -/
structure System (a a' B D : ℝ) (nn : ℕ → ℕ) (n : ℕ) (row col : V → S) (W : V → V → ℝ) : Prop extends
    Analytic a B D nn n row col W where
  diag : ∀ x, W x x = 0
  nonempty : ∀ s, ∃ x, row x = s
  passages : ∀ s, ((univ.filter fun x => row x = s ∧ col x ≠ row x).card : ℝ) ≤ (n : ℝ) ^ a'

/-- `W` is the matrix of arc marginals of a random Hamiltonian circuit of its support. -/
def Realizable (W : V → V → ℝ) : Prop :=
  ∃ ν : Equiv.Perm V → ℝ, CircuitLaw W ν ∧ ∀ x y, marg ν x y = W x y

/-- The criterion for direct arcs: necessity and sufficiency of (NC0), with the entropy bound. No bound on the number of blocks. -/
def DirectTheorem : Prop :=
  ∀ a a' B D : ℝ, 0 < a → a < 1 → 0 ≤ a' → a' < a → 1 ≤ B → 1 ≤ D → ∀ nn : ℕ → ℕ,
    ∃ n₀ : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n ≥ n₀,
    ∀ (V S : Type) [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] (row col : V → S) (W : V → V → ℝ),
      System a a' B D nn n row col W →
        (Realizable W ↔ DirectCondition row col W) ∧
        (DirectCondition row col W → ∃ ν : Equiv.Perm V → ℝ, CircuitLaw W ν ∧ (∀ x y, marg ν x y = W x y) ∧
          matEntropy W - Fintype.card V - ε n * Fintype.card V ≤ entropy ν)

end Blocks.Direct
