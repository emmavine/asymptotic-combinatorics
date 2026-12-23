module

public import RuskeySavage.Foundations.Hypercube

@[expose] public section

/-!
# Definitions

Sets of edges are finite sets `F : Finset (Sym2 α)`. The degree, matchings, linear forests and Hamiltonian cycles are
defined directly on such sets; `Foundations/Components.lean` compares forests and Hamiltonian cycles with the notions of
Mathlib. The vertices of `Q_n` are the functions `Fin n → Bool`.
-/

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

section Generic

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Degree of `v` in the set of edges `F`. -/
def deg (F : Finset (Sym2 α)) (v : α) : ℕ := (F.filter (fun e => v ∈ e)).card

/-- Vertices covered by `F`. -/
def verts (F : Finset (Sym2 α)) : Finset α := univ.filter (fun v => 0 < deg F v)

/-- Vertices not covered by `F`. -/
def uncovered (F : Finset (Sym2 α)) : Finset α := univ.filter (fun v => deg F v = 0)

/-- No edge of `F` is a loop. -/
def IsLoopless (F : Finset (Sym2 α)) : Prop := ∀ e ∈ F, ¬ e.IsDiag

/-- `M` is a matching of the graph `G`: its elements are edges of `G`, pairwise disjoint. -/
def IsMatchingOf (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ v, deg M v ≤ 1

/-- `M` is a perfect matching of `G`. -/
def IsPerfectMatchingOf (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  IsMatchingOf G M ∧ ∀ v, deg M v = 1

/-- `M` is a matching of `G` to which no edge can be added. -/
def IsMaximalMatchingOf (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  IsMatchingOf G M ∧ ∀ e ∈ G.edgeSet, e ∉ M → ¬ IsMatchingOf G (insert e M)

/-- `M` is a matching of `G` whose edges have both ends in `R`. With `G = ⊤` this is a family of disjoint pairs
of elements of `R`. -/
def IsMatchingOn (G : SimpleGraph α) (R : Finset α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ R) ∧ ∀ v, deg M v ≤ 1

/-- `M` is a perfect matching of the graph induced by `G` on `R`. With `G = ⊤` it is a pairing of `R`. -/
def IsPerfectMatchingOn (G : SimpleGraph α) (R : Finset α) (M : Finset (Sym2 α)) : Prop :=
  IsMatchingOn G R M ∧ ∀ v ∈ R, deg M v = 1

/-- `F` has no cycle, in the form: every nonempty part of `F` has a vertex of degree one. For loopless sets of edges
this is equivalent to the absence of cycles (`isAcyc_iff_isAcyclic`). -/
def IsAcyc (F : Finset (Sym2 α)) : Prop :=
  ∀ S ⊆ F, S.Nonempty → ∃ v, deg S v = 1

/-- Linear forest: no loop, degrees at most two, no cycle. The components are paths, isolated vertices included. -/
def IsLinearForest (F : Finset (Sym2 α)) : Prop :=
  IsLoopless F ∧ (∀ v, deg F v ≤ 2) ∧ IsAcyc F

/-- The simple graph with set of edges `F`. -/
def edgeGraph (F : Finset (Sym2 α)) : SimpleGraph α := SimpleGraph.fromEdgeSet (F : Set (Sym2 α))

/-- `u` and `v` are in the same component of `F`. -/
def Reach (F : Finset (Sym2 α)) (u v : α) : Prop := (edgeGraph F).Reachable u v

/-- `C` is a Hamiltonian cycle of the graph induced by `G` on `R`: a set of edges of `G` with ends in `R`,
of degree two at every vertex of `R`, and connected. See `isHamCycleOn_iff` for the comparison with Mathlib. -/
def IsHamCycleOn (G : SimpleGraph α) (R : Finset α) (C : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ C, e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ R) ∧ (∀ v ∈ R, deg C v = 2) ∧
    ∀ u ∈ R, ∀ v ∈ R, Reach C u v

/-- Some Hamiltonian cycle of `G` contains `M`. -/
def ExtendsToHC (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  ∃ C, IsHamCycleOn G univ C ∧ M ⊆ C

/-- The pairing `P` of `R` is contained in a Hamiltonian cycle of the complete graph on `R` whose other edges
are edges of `G`. -/
def ExtendsInK (G : SimpleGraph α) (R : Finset α) (P : Finset (Sym2 α)) : Prop :=
  ∃ C, IsHamCycleOn ⊤ R C ∧ P ⊆ C ∧ ∀ e ∈ C, e ∉ P → e ∈ G.edgeSet

/-- Every pairing of `R` is contained in a Hamiltonian cycle of the complete graph on `R` whose other edges are
edges of `G`. -/
def IsPH (G : SimpleGraph α) (R : Finset α) : Prop :=
  Even R.card ∧ ∀ P, IsPerfectMatchingOn ⊤ R P → ExtendsInK G R P

/-- The same property for all the vertices of `G`. -/
def IsPHGraph (G : SimpleGraph α) : Prop := IsPH G univ

/-- Edges of `F` with both ends in `T`. -/
def inside (F : Finset (Sym2 α)) (T : Finset α) : Finset (Sym2 α) :=
  F.filter (fun e => ∀ v ∈ e, v ∈ T)

end Generic

/-- Vertices of `Q_n`: words of `n` bits. -/
abbrev V (n : ℕ) := Fin n → Bool

/-- The hypercube `Q_n`. -/
abbrev Q (n : ℕ) : SimpleGraph (V n) := Gray3.Q n

section Cube

variable {n : ℕ}

/-- `v^j`: the bit `j` of `v` is flipped. -/
def flip (j : Fin n) (v : V n) : V n := Function.update v j (!v j)

/-- Number of bits equal to one. -/
def wt (v : V n) : ℕ := (univ.filter (fun i => v i = true)).card

/-- Parity of a vertex: even if it has an even number of ones. -/
def IsEvenV (v : V n) : Prop := Even (wt v)

instance (v : V n) : Decidable (IsEvenV v) := inferInstanceAs (Decidable (Even _))

/-- The edge `e` has direction `j`. -/
def IsDir (j : Fin n) (e : Sym2 (V n)) : Prop := ∃ v, e = s(v, flip j v)

/-- Ball for the Hamming distance. -/
def ball (v : V n) (r : ℕ) : Finset (V n) := univ.filter (fun u => hammingDist v u ≤ r)

end Cube

section Matching

variable {n : ℕ}

/-- Demand of a vertex: `b_v = 2 - deg_M v`. -/
def bdem (M : Finset (Sym2 (V n))) (v : V n) : ℕ := 2 - deg M v

/-- Free edge: an edge of `Q_n` that is not in `M`. -/
def IsFree (M : Finset (Sym2 (V n))) (e : Sym2 (V n)) : Prop := e ∈ (Q n).edgeSet ∧ e ∉ M

open Classical in
/-- Number of free edges of direction `s`. -/
noncomputable def Wcount (M : Finset (Sym2 (V n))) (s : Fin n) : ℕ :=
  (univ.filter (fun e : Sym2 (V n) => IsFree M e ∧ IsDir s e)).card

end Matching

section Fibers

variable {n : ℕ}

/-- The coordinates in `D` are replaced by zero. -/
def proj (D : Finset (Fin n)) (v : V n) : V n := fun i => if i ∈ D then false else v i

/-- The coordinates of `y` in `D` are zero. -/
def IsIndex (D : Finset (Fin n)) (y : V n) : Prop := ∀ i ∈ D, y i = false

end Fibers

end RuskeySavage
