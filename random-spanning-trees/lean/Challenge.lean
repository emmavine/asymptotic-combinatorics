module

public import Mathlib

/-!
# Two conjectures on random minimum spanning trees

This file states the results with Mathlib only. It is the file to read. The proofs are in `Solution.lean`.

`G` is a finite simple graph. Its edges get independent costs, uniform on `[0,1]`. `mst G` is the expected minimum
total cost of a spanning tree. Five statements are proved, without any hypothesis:

* `conjectureOne`: if the degrees are close to `r`, then `mst G ~ ζ(3) n / r` when the edge connectivity tends to infinity
  (Conjecture 1 of Frieze, Ruszinkó and Thoma, 2000);
* `conjectureTwo`: `mst G ≤ (ζ(3) + 1/2 + o(1)) n / δ` for every connected graph of minimum degree `δ → ∞`
  (Conjecture 2 of the same authors);
* `highConnectivity`: a stronger form of the first one, where the ratio of the degrees only has to tend to `1`;
* `separation`: the cost is, up to `o(n/d)` in every `L^p`, the sum of a constant given by a branching process and of the
  minimum cost of a spanning tree of the quotient of `G` by its blocks;
* `blocksUnique`: the partition into blocks exists and does not depend on the choices.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal

namespace SpanningTree

universe u

/-! ## The minimum spanning tree -/

section
variable {V : Type u} [Fintype V]

/-- Total cost of the edges of `T` (a subgraph of `G`), for the edge costs `c`. -/
noncomputable def treeCost (G : SimpleGraph V) (c : G.edgeSet → ℝ) (T : SimpleGraph V) : ℝ :=
  ∑ e : G.edgeSet, if (e : Sym2 V) ∈ T.edgeSet then c e else 0

/-- Minimum cost of a spanning tree of `G`: the random variable `L(G)` of the article.
A spanning tree is a tree `T` on the same vertex set with `T ≤ G`. -/
noncomputable def minTreeCost (G : SimpleGraph V) (c : G.edgeSet → ℝ) : ℝ :=
  ⨅ T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}, treeCost G c T

/-- Independent edge costs, uniform on `[0,1]`. -/
noncomputable def uniformCosts (G : SimpleGraph V) : Measure (G.edgeSet → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Expected cost of the minimum spanning tree. -/
noncomputable def mst (G : SimpleGraph V) : ℝ := ∫ c, minTreeCost G c ∂(uniformCosts G)

end

/-- `ζ(3) = 1 + 1/8 + 1/27 + ...`. -/
noncomputable def zeta3 : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3

/-! ## The two conjectures of Frieze, Ruszinkó and Thoma (2000) -/

/-- The first conjecture: the degrees lie between `r` and `(1+α) r` with `α = O(r^(-1/3))` (constant
`C`), and the error `ε` depends on the edge connectivity only (and on `C`), and tends to `0`.
`G.IsEdgeConnected l` means that `G` stays connected when fewer than `l` edges are removed. -/
def ConjectureOne : Prop :=
  ∀ C : ℝ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (l : ℕ) (r α : ℝ), 0 < r →
      α ≤ C * r ^ (-(1 / 3) : ℝ) →
      G.Connected → G.IsEdgeConnected l →
      r ≤ G.minDegree → (G.maxDegree : ℝ) ≤ (1 + α) * r →
      |mst G - (Fintype.card V : ℝ) / r * zeta3| ≤ ε l * ((Fintype.card V : ℝ) / r)

/-- The second conjecture (Corollary 3 of the article): `mst G ≤ (n/δ) (ζ(3) + 1/2 + ε(δ))` for every
connected graph with `n` vertices and minimum degree `δ`, where `ε(δ) → 0` as `δ → ∞`. -/
def ConjectureTwo : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
      mst G ≤ (Fintype.card V : ℝ) / G.minDegree * (zeta3 + 1 / 2 + ε G.minDegree)

/-- Corollary 2 of the article, a stronger form of the first conjecture:
`mst G = (n/δ) (ζ(3) + O(ε(l, η)))` for every connected graph with `n` vertices, minimum degree `δ`,
maximum degree at most `(1+η) δ`, which is `l`-edge-connected; here `ε(l, η) → 0` when `l → ∞` and
`η → 0`. -/
def HighConnectivity : Prop :=
  ∃ ε : ℕ → ℝ → ℝ, Tendsto (fun p : ℕ × ℝ => ε p.1 p.2) (atTop ×ˢ 𝓝[≥] 0) (𝓝 0) ∧
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (l : ℕ) (η : ℝ), 0 ≤ η →
      G.Connected → G.IsEdgeConnected l → (G.maxDegree : ℝ) ≤ (1 + η) * G.minDegree →
      |mst G - (Fintype.card V : ℝ) / G.minDegree * zeta3|
        ≤ ε l η * ((Fintype.card V : ℝ) / G.minDegree)

/-! ## Separation of the cost -/

section
variable {V : Type u} [Fintype V]

/-! ### Blocks.  A partition of `V` is given by the relation "in the same part". -/

/-- Number of edges of `G` with one end in `A` and the other in `B`. -/
noncomputable def edgesBetween (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  (Finset.univ.filter fun e : G.edgeSet => ∃ a ∈ A, ∃ b ∈ B, (e : Sym2 V) = s(a, b)).card

/-- `A` and `B` divide a part of the partition `r` into two nonempty sets. -/
def Divides (r : Setoid V) (A B : Finset V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ ∃ v, ∀ w, (w ∈ A ∨ w ∈ B) ↔ r v w

/-- The partition obtained from `r` by dividing the part `A ∪ B` into `A` and `B`. -/
def divide (r : Setoid V) (A : Finset V) : Setoid V where
  r v w := r v w ∧ (v ∈ A ↔ w ∈ A)
  iseqv := ⟨fun _ => ⟨r.refl _, Iff.rfl⟩, fun h => ⟨r.symm h.1, h.2.symm⟩,
    fun h h' => ⟨r.trans h.1 h'.1, h.2.trans h'.2⟩⟩

/-- Partitions obtained from the one-part partition by successive divisions of a part into two
nonempty sets with fewer than `h` edges between them. -/
inductive Reached (G : SimpleGraph V) (h : ℕ) : Setoid V → Prop
  | start : Reached G h ⊤
  | step (r : Setoid V) (A B : Finset V) : Reached G h r → Divides r A B →
      edgesBetween G A B < h → Reached G h (divide r A)

/-- The partition into `h`-blocks: it is reached by divisions, and no division is possible. -/
def IsBlockPartition (G : SimpleGraph V) (h : ℕ) (r : Setoid V) : Prop :=
  Reached G h r ∧ ∀ A B, Divides r A B → h ≤ edgesBetween G A B

/-! ### The quotient.  Its vertices are the parts, and every edge of `G` is an edge of the
quotient, with the same cost (loops are never in a spanning tree). -/

/-- The graph on the parts formed by the edges in `F`. -/
def quotientGraph (G : SimpleGraph V) (r : Setoid V) (F : Finset G.edgeSet) :
    SimpleGraph (Quotient r) :=
  SimpleGraph.fromRel fun p q => ∃ v w, Quotient.mk r v = p ∧ Quotient.mk r w = q ∧
    ∃ e ∈ F, (e : Sym2 V) = s(v, w)

/-- `F` is the edge set of a spanning tree of the multigraph `G / r`. -/
def IsQuotientTree (G : SimpleGraph V) (r : Setoid V) (F : Finset G.edgeSet) : Prop :=
  (quotientGraph G r F).Connected ∧ F.card + 1 = Fintype.card (Quotient r)

/-- Minimum cost of a spanning tree of `G / r`. -/
noncomputable def quotientCost (G : SimpleGraph V) (r : Setoid V) (c : G.edgeSet → ℝ) : ℝ :=
  ⨅ F : {F : Finset G.edgeSet // IsQuotientTree G r F}, ∑ e ∈ F.1, c e

/-! ### The branching process.  An individual is described by the list of its ancestors, itself
included and the first individual excluded, youngest first; each entry `(w, i)` gives the type `w`
and the rank `i` among the siblings of the same type.  `ξ a w` is the number of children of type `w`
of the individual `a`, used only if `w` is a neighbour of the type of `a`. -/

/-- The type of an individual; `o` is the type of the first individual. -/
def typeOf (o : V) : List (V × ℕ) → V
  | [] => o
  | (w, _) :: _ => w

/-- The individual `a` is born. -/
def Born (G : SimpleGraph V) (o : V) (ξ : List (V × ℕ) → V → ℕ) : List (V × ℕ) → Prop
  | [] => True
  | (w, i) :: a => Born G o ξ a ∧ G.Adj (typeOf o a) w ∧ i < ξ a w

/-- Total number of individuals. -/
noncomputable def totalSize (G : SimpleGraph V) (o : V) (ξ : List (V × ℕ) → V → ℕ) : ℕ∞ :=
  {a | Born G o ξ a}.encard

/-- All the numbers of children are independent, with the Poisson law of mean `m`. -/
noncomputable def childLaw (V : Type u) [Fintype V] (m : ℝ≥0) :
    Measure (List (V × ℕ) → V → ℕ) :=
  Measure.infinitePi fun _ => Measure.pi fun _ => poissonMeasure m

/-- `E (1 / |T_x(G,d)|)`, where `1/∞ = 0` and the type of the first individual is uniform. -/
noncomputable def meanRecip (G : SimpleGraph V) (d : ℕ) (x : ℝ) : ℝ :=
  (∑ o : V, ∫ ξ, ((totalSize G o ξ : ℝ≥0∞)⁻¹).toReal ∂(childLaw V (x / d).toNNReal))
    / Fintype.card V

/-- The number `A(G,d)`: the integral of `meanRecip` over `x > 0`. -/
noncomputable def localConstant (G : SimpleGraph V) (d : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), meanRecip G d x

end

/-- Theorem 1 of the article.  For every `p ≥ 1` there is `ε(d) → 0` such that, for every connected
graph `G` with `n` vertices and minimum degree at least `d ≥ 1`, and for its partition `r` into
`K`-blocks, `K = ⌈√d⌉`: the `L^p` norm of `L(G) - (n/d) A(G,d) - L(G/r)` is at most `ε(d) n/d`, and
the number of blocks is at most `(1 + ε(d)) n/d`. -/
def Separation : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (d : ℕ) (r : Setoid V),
      G.Connected → 1 ≤ d → d ≤ G.minDegree → IsBlockPartition G ⌈Real.sqrt d⌉₊ r →
      eLpNorm (fun c => minTreeCost G c - (Fintype.card V : ℝ) / d * localConstant G d
          - quotientCost G r c) (ENNReal.ofReal p) (uniformCosts G)
        ≤ ENNReal.ofReal (ε d * ((Fintype.card V : ℝ) / d)) ∧
      (Fintype.card (Quotient r) : ℝ) ≤ (1 + ε d) * ((Fintype.card V : ℝ) / d)

/-- The partition into `h`-blocks exists and does not depend on the order of the divisions. -/
def BlocksUnique : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (h : ℕ), ∃! r : Setoid V, IsBlockPartition G h r

/-! ## The theorems -/

/-- The first conjecture. -/
theorem conjectureOne : ConjectureOne.{u} := by
  sorry

/-- The second conjecture. -/
theorem conjectureTwo : ConjectureTwo.{u} := by
  sorry

/-- High edge connectivity. -/
theorem highConnectivity : HighConnectivity.{u} := by
  sorry

/-- Separation of the cost. -/
theorem separation : Separation.{u} := by
  sorry

/-- Existence and uniqueness of the partition into blocks. -/
theorem blocksUnique : BlocksUnique.{u} := by
  sorry

end SpanningTree
