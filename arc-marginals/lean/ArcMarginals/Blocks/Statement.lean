module

public import ArcMarginals.Realization.Theorem

@[expose] public section

/-!
# Block matrices without direct arcs: statement

`V` is the vertex set, `S` the set of blocks. A vertex `v` is a row of the block `row v` (its out-arcs belong to
that block) and a column of the block `col v` (its in-arcs belong to that block). `W x y ≠ 0` forces
`row x = col y`. A vertex with `row v ≠ col v` is a *passage* vertex. A *direct arc* joins a vertex entering a
block to a vertex leaving it: `W x y` with `col x ≠ row x` and `row y ≠ col y`.
(Article: the section on matrices with several blocks; there `row = t`, `col = h`.)
-/

namespace Blocks

open Finset Filter Topology Realization

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- The hypotheses (H1), (H3), (H4), (H5) of the realization theorem, block by block: rows `R`, columns `C`,
`row` and `col` give the block of a row and of a column. -/
structure Analytic {R C S : Type} [Fintype R] [Fintype C] [DecidableEq S] (a B D : ℝ) (nn : ℕ → ℕ) (n : ℕ)
    (row : R → S) (col : C → S) (W : R → C → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ W x y
  row_sum : ∀ x, ∑ y, W x y = 1
  col_sum : ∀ y, ∑ x, W x y = 1
  support : ∀ x y, W x y ≠ 0 → row x = col y
  size : ∀ s, Real.log (univ.filter fun x => row x = s).card ≤ (n : ℝ) ^ D
  gap : ∀ s, HasBlockGap W (univ.filter fun x => row x = s) (univ.filter fun y => col y = s) ((n : ℝ) ^ (-B))
  floor : ∀ x y, W x y ≠ 0 → (n : ℝ) ^ (-D) ≤ W x y
  localNorm : ∀ s, ∀ E : ℕ, nn E ≤ n → ∀ (P : Finset R) (Q : Finset C), (∀ x ∈ P, row x = s) →
    (∀ y ∈ Q, col y = s) → (P.card : ℝ) ≤ (n : ℝ) ^ E → (Q.card : ℝ) ≤ (n : ℝ) ^ E →
    LocalNormLE W P Q ((n : ℝ) ^ (-a))

/-- The digraph of blocks, seen as an undirected graph: an arc `col y → row (τ y)` for every column `y`. -/
def blockGraph {R C S : Type} (row : R → S) (col : C → S) (τ : C → R) : SimpleGraph S :=
  SimpleGraph.fromRel fun u v => ∃ y, col y = u ∧ row (τ y) = v

/-- The hypotheses of the block theorem for a matrix on the vertex set `V`. -/
structure BlockSystem (a B D : ℝ) (nn : ℕ → ℕ) (n : ℕ) (row col : V → S) (W : V → V → ℝ) : Prop extends
    Analytic a B D nn n row col W where
  diag : ∀ x, W x x = 0
  connected : (blockGraph row col id).Preconnected
  noDirect : ∀ x y, col x ≠ row x → row y ≠ col y → W x y = 0

/-- The conclusion: a law on the Hamiltonian circuits of the support with exact marginals, entropy, thinness in
each block and pair probabilities. -/
structure BlockLaw (D C₀ εn : ℝ) (n : ℕ) (row : V → S) (W : V → V → ℝ) (ν : Equiv.Perm V → ℝ) : Prop where
  law : CircuitLaw W ν
  marginal : ∀ x y, marg ν x y = W x y
  ent : matEntropy W - Fintype.card V - εn * Fintype.card V ≤ entropy ν
  thin : ∀ σ, ν σ ≠ 0 → ∀ (s : S) (f g : V → ℝ),
    ∑ x ∈ univ.filter (fun x => row x = s), (f x - g (σ x)) ^ 2 ≤
      C₀ * ∑ x ∈ univ.filter (fun x => row x = s), ∑ y, W x y * (f x - g y) ^ 2
  pairs : ∀ x y x' y', (x, y) ≠ (x', y') →
    prob ν (fun σ => σ x = y ∧ σ x' = y') ≤ (n : ℝ) ^ D * W x y * W x' y'

/-- Same quantifiers as `Realization.RealizationTheorem`. No bound on the number of blocks or passages. -/
def BlockTheorem : Prop :=
  ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∃ C₀ : ℝ, ∀ nn : ℕ → ℕ,
    ∃ n₀ : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n ≥ n₀,
    ∀ (V S : Type) [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] (row col : V → S) (W : V → V → ℝ),
      BlockSystem a B D nn n row col W → ∃ ν, BlockLaw D C₀ (ε n) n row W ν

end Blocks
