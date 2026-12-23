module

public import Mathlib

/-!
# Pairwise compatible Euler tours up to an additive constant: the statements to read

This file imports only Mathlib. Graphs are finite; loops and parallel edges are allowed.

* A graph with vertex type `V` and edge type `E` is given by the two ends of every edge (`Ends`). The same data describe a
  digraph, whose arcs go from `tail` to `head`. For an undirected graph the reference direction plays no role.
* Every edge `e` has two *edge-ends*, `(e, false)` and `(e, true)`. The degree of a vertex is the number of edge-ends there, so
  a loop counts twice.
* An *Euler tour* is a cyclic sequence which uses every edge exactly once. A *transition* is a pair of consecutive edge-ends, at
  the same vertex; in a digraph, an ordered pair of consecutive arcs.
* Two tours are *compatible* if they have no transition in common.
* A *list* is a set of forbidden transitions in which every edge-end occurs at most `b` times.

The four theorems at the end are the statements to be proved; their `sorry` are intentional. They are proved under the same
names in the modules imported by `Solution.lean`, with the same definitions (`Jackson/Statement.lean`). The constants are not
explicit. Jackson's exact conjecture is not one of these statements, and it is not proved.
-/

@[expose] public section

namespace CompatibleTours

open Finset

/-- The two ends of every edge (or the tail and the head of every arc). -/
structure Ends (V E : Type) where
  tail : E → V
  head : E → V

variable {V E : Type}

namespace Ends

/-- Any two vertices are joined by a walk (directions are ignored). -/
def Connected (G : Ends V E) : Prop :=
  Nonempty V ∧ ∀ u v, Relation.ReflTransGen
    (fun x y => ∃ e, (G.tail e = x ∧ G.head e = y) ∨ (G.tail e = y ∧ G.head e = x)) u v

/-! ## Undirected graphs -/

/-- The vertex of an edge-end; the ends of `e` are `(e, false)` and `(e, true)`. -/
def at_ (G : Ends V E) (h : E × Bool) : V := if h.2 then G.head h.1 else G.tail h.1

variable [Fintype E] [DecidableEq V]

/-- The degree of a vertex: the number of edge-ends there (a loop counts twice). -/
def degree (G : Ends V E) (v : V) : ℕ := (univ.filter fun h : E × Bool => G.at_ h = v).card

omit [DecidableEq V] in
/-- An Euler tour: a cyclic sequence of the edges, each used once. At step `i` the edge `edge i` is left behind through
its end `(edge i, out i)`, and entered at the other end; the exit of a step and the entry of the next are at the same
vertex. -/
structure Tour (G : Ends V E) where
  edge : ZMod (Fintype.card E) → E
  out : ZMod (Fintype.card E) → Bool
  bij : Function.Bijective edge
  next : ∀ i, G.at_ (edge i, out i) = G.at_ (edge (i + 1), !out (i + 1))

/-- The transitions of a tour: pairs of consecutive edge-ends, without order. -/
def Tour.transitions {G : Ends V E} (T : G.Tour) : Set (Sym2 (E × Bool)) :=
  Set.range fun i => s((T.edge i, T.out i), (T.edge (i + 1), !T.out (i + 1)))

/-- Two tours are compatible if they have no common transition. -/
def Tour.Compatible {G : Ends V E} (T T' : G.Tour) : Prop := Disjoint T.transitions T'.transitions

/-- A list of forbidden transitions in which every edge-end occurs at most `b` times. -/
def IsList (b : ℕ) (L : Set (Sym2 (E × Bool))) : Prop := ∀ h, {t ∈ L | h ∈ t}.encard ≤ b

/-- One can construct `k` further tours one after the other, without any transition in `used`, pairwise compatible, the
`i`-th avoiding an `i`-th list which is only revealed when the previous tours are known. -/
def Online (G : Ends V E) (b : ℕ) : ℕ → Set (Sym2 (E × Bool)) → Prop
  | 0, _ => True
  | k + 1, used => ∀ L, IsList b L → ∃ T : G.Tour, Disjoint T.transitions used ∧ Disjoint T.transitions L ∧
      Online G b k (used ∪ T.transitions)

/-! ## Digraphs -/

/-- The number of arcs that leave `v`. -/
def outDegree (G : Ends V E) (v : V) : ℕ := (univ.filter fun e => G.tail e = v).card
/-- The number of arcs that enter `v`. -/
def inDegree (G : Ends V E) (v : V) : ℕ := (univ.filter fun e => G.head e = v).card

omit [DecidableEq V] in
/-- An Euler tour of a digraph. -/
structure DiTour (G : Ends V E) where
  arc : ZMod (Fintype.card E) → E
  bij : Function.Bijective arc
  next : ∀ i, G.head (arc i) = G.tail (arc (i + 1))

/-- The transitions of a directed tour: ordered pairs of consecutive arcs. -/
def DiTour.transitions {G : Ends V E} (T : G.DiTour) : Set (E × E) := Set.range fun i => (T.arc i, T.arc (i + 1))

/-- Two directed tours are compatible if they have no common transition. -/
def DiTour.Compatible {G : Ends V E} (T T' : G.DiTour) : Prop := Disjoint T.transitions T'.transitions

/-- Forbidden transitions: every arc occurs at most `b` times as first and at most `b` times as second arc. -/
def IsDiList (b : ℕ) (L : Set (E × E)) : Prop := ∀ e, {t ∈ L | t.1 = e}.encard ≤ b ∧ {t ∈ L | t.2 = e}.encard ≤ b

/-- The analogue of `Online` for digraphs. -/
def DiOnline (G : Ends V E) (b : ℕ) : ℕ → Set (E × E) → Prop
  | 0, _ => True
  | k + 1, used => ∀ L, IsDiList b L → ∃ T : G.DiTour, Disjoint T.transitions used ∧ Disjoint T.transitions L ∧
      DiOnline G b k (used ∪ T.transitions)

end Ends

open Ends

/-- **Undirected graphs.** A connected graph with even degrees, all at least `δ`, has `δ - C` pairwise compatible Euler
tours, with an absolute constant `C` (no explicit value is given; for `δ ≤ C` the statement is empty). -/
def UndirectedTheorem : Prop :=
  ∃ C : ℕ, ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : Ends V E), G.Connected →
    (∀ v, Even (G.degree v)) → ∀ δ : ℕ, (∀ v, δ ≤ G.degree v) →
    ∃ T : Fin (δ - C) → G.Tour, ∀ i j, i ≠ j → (T i).Compatible (T j)

/-- **Digraphs.** A connected digraph whose in-degrees and out-degrees are equal, and at least `δ`, has `δ - C` pairwise
compatible Euler tours, with an absolute constant `C`. -/
def DirectedTheorem : Prop :=
  ∃ C : ℕ, ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : Ends V E), G.Connected →
    (∀ v, G.inDegree v = G.outDegree v) → ∀ δ : ℕ, (∀ v, δ ≤ G.outDegree v) →
    ∃ T : Fin (δ - C) → G.DiTour, ∀ i j, i ≠ j → (T i).Compatible (T j)

/-- **Undirected graphs with forbidden transitions**, revealed one tour after the other. The constant depends only on `b`. -/
def UndirectedOnline : Prop :=
  ∀ b : ℕ, ∃ C : ℕ, ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : Ends V E), G.Connected →
    (∀ v, Even (G.degree v)) → ∀ δ : ℕ, (∀ v, δ ≤ G.degree v) → G.Online b (δ - C) ∅

/-- **Digraphs with forbidden transitions**, revealed one tour after the other. The constant depends only on `b`. -/
def DirectedOnline : Prop :=
  ∀ b : ℕ, ∃ C : ℕ, ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : Ends V E), G.Connected →
    (∀ v, G.inDegree v = G.outDegree v) → ∀ δ : ℕ, (∀ v, δ ≤ G.outDegree v) → G.DiOnline b (δ - C) ∅

end CompatibleTours

/-! ## The theorems -/

namespace Jackson
open CompatibleTours

/-- `δ - C` pairwise compatible Euler tours of an undirected graph. -/
theorem undirectedTheorem : UndirectedTheorem := sorry

/-- `δ - C` pairwise compatible Euler tours of a digraph. -/
theorem directedTheorem : DirectedTheorem := sorry

/-- The same for undirected graphs, with lists of forbidden transitions revealed one after the other. -/
theorem undirectedOnline : UndirectedOnline := sorry

/-- The same for digraphs, with lists of forbidden transitions revealed one after the other. -/
theorem directedOnline : DirectedOnline := sorry

end Jackson
