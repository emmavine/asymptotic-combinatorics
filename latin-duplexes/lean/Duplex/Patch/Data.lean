module

public import Duplex.Patch.Gauge
public import Duplex.Scales.Exponents

@[expose] public section

/-!
# The data of the exchange of cells

`Site` contains what does not depend on the centre: cells, kept domain `C`, marks, signatures `a` and charges `c`.
`Request` contains the demands of one centre. Three structures of hypotheses follow, then the output `IsPatch`.
-/

namespace Duplex.Patch
open Finset Scales
open scoped Classical

/-- Independent of the centre. `X₀ ⊆ X ⊆ marks`. -/
structure Site (V Cell G : Type*) [AddCommGroup G] where
  A : Cell → Finset V
  C : Finset Cell
  marks : Finset V
  X : Finset V
  X₀ : Finset V
  a : V → G
  c : V → ℝ
  gauge : Gauge G

/-- The demands of one centre. `O`: cells off the domain which touch the centre. `init`: those with a letter of `X₀`.
`free`: those without mark. `place v k`: the cell of the mark `v` and of one central letter, or `none` if the place is empty.
`odd`: the exceptional places. `rare`: the demands which need partial sums. `ent q`: the collection of entries of the demand `q`;
its entry at the mark `v` takes the position of the place `place v (side q v)`. `kept`: initial demands which are not changed. -/
structure Request (V Cell : Type*) where
  O : Finset Cell
  init : Finset Cell
  free : Finset Cell
  kept : Finset Cell
  odd : Finset Cell
  rare : Finset Cell
  place : V → Fin 2 → Option Cell
  lev : Cell → ℕ
  pivot : Cell → Option V
  ent : Cell → Finset Cell
  side : Cell → V → Fin 2

noncomputable section

variable {V Cell G : Type*} [AddCommGroup G]

/-- Number of cells of `P` at the letter `v`. -/
def Site.deg (T : Site V Cell G) (P : Finset Cell) (v : V) : ℕ := #{e ∈ P | v ∈ T.A e}

/-- Signature of a cell. -/
def Site.sig (T : Site V Cell G) (e : Cell) : G := ∑ v ∈ T.A e, T.a v

/-- Signature of a place; an empty place counts zero. -/
def Site.osig (T : Site V Cell G) (o : Option Cell) : G := o.elim 0 T.sig

namespace Request

variable (D : Request V Cell)

/-- The demands which are changed by exchanges. -/
def need : Finset Cell := D.free ∪ D.odd

/-- The letter which may be used although it is forbidden. -/
def own (q : Cell) : Finset V := (D.pivot q).toFinset

/-- Value of the entry `e` of the collection of `q`: its signature minus the one of the place which it replaces. -/
def val (T : Site V Cell G) (q e : Cell) : G :=
  T.sig e - ∑ v ∈ T.A e ∩ T.marks, T.osig (D.place v (D.side q v))

end Request

/-- Allowed error at the level `i`. -/
def err (E : Exps) (n i : ℕ) : ℝ := n ^ᵣ (-1 - E.s i - 100 * E.b)

/-- Number of candidates at the level `i`. -/
def room (E : Exps) (n i : ℕ) : ℝ := n ^ᵣ (E.s i + 20 * E.b)

variable [Fintype V] [Fintype Cell]

/-- Hypotheses on the square, on the marks and on the charges. -/
structure Site.Valid (T : Site V Cell G) (E : Exps) (n : ℕ) : Prop where
  three : ∀ e, #(T.A e) = 3
  linear : ∀ e e' v w, v ≠ w → v ∈ T.A e → w ∈ T.A e → v ∈ T.A e' → w ∈ T.A e' → e = e'
  X₀_sub : T.X₀ ⊆ T.X
  X_sub : T.X ⊆ T.marks
  c_nonneg : ∀ v, 0 ≤ T.c v
  c_X : ∀ v ∈ T.X, T.c v = 0
  c_sum : ∑ v, T.c v ≤ n ^ᵣ (2 * E.u)

/-- Hypotheses on the demands of a retained centre; `m` is the last layer. -/
structure Request.Valid (D : Request V Cell) (T : Site V Cell G) (E : Exps) (n m : ℕ) : Prop where
  m_le : m ≤ E.top
  free_marks : ∀ e ∈ D.free, Disjoint (T.A e) T.marks
  place_marks : ∀ v k e, D.place v k = some e → v ∈ T.marks ∧ v ∉ T.X₀ ∧ T.A e ∩ T.marks = {v}
  place_ne : ∀ v e, D.place v 0 = some e → D.place v 1 ≠ some e
  place_X : ∀ v ∈ T.X, v ∉ T.X₀ → ∀ k, (D.place v k).isSome
  sum_O : ∑ e ∈ D.O, T.sig e = ∑ e ∈ D.init, T.sig e + ∑ e ∈ D.free, T.sig e + ∑ v, ∑ k, T.osig (D.place v k)
  /-- No demand is above the last layer, and the number at each level is small. -/
  lev_free : ∀ e ∈ D.free, D.lev e ≤ m
  lev_place : ∀ v k e, D.place v k = some e → D.lev e ≤ m
  count : ∀ i, (#{e | (e ∈ D.free ∨ ∃ v k, D.place v k = some e) ∧ D.lev e = i} : ℝ) ≤ n ^ᵣ (E.s i + 2 * E.b)
  odd_place : ∀ e ∈ D.odd, ∃ v k, D.place v k = some e
  /-- A place which is not exceptional can be realised by many cells at its mark. -/
  normal : ∀ v k e, D.place v k = some e → e ∉ D.odd → ∃ F : Finset Cell, room E n (D.lev e) ≤ #F ∧
    ∀ e' ∈ F, e' ∉ T.C ∧ T.A e' ∩ T.marks = {v} ∧ T.sig e' - T.sig e ∈ T.gauge.ball (err E n (D.lev e))
  /-- The partner of an exception is empty or not exceptional, and it is the place used by its collection. -/
  partner : ∀ v k e, D.place v k = some e → e ∈ D.odd →
    D.side e v ≠ k ∧ ∀ e', D.place v (D.side e v) = some e' → e' ∉ D.odd
  ent_spec : ∀ q ∈ D.need, ∀ e ∈ D.ent q, e ∉ T.C ∧ Disjoint (T.A e) T.X₀ ∧
    ∀ v ∈ T.A e, v ∈ T.marks → ∀ e', D.place v (D.side q v) = some e' → e' ∉ D.odd
  /-- Many entries with a value close to the one of the demand, and disjoint except for the pivot. -/
  plenty : ∀ q ∈ D.need, q ∉ D.rare → ∃ F ⊆ D.ent q, room E n (D.lev q) ≤ #F ∧
    (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → T.A e ∩ T.A e' ⊆ D.own q) ∧
    ∀ e ∈ F, D.val T q e - D.val T q q ∈ T.gauge.ball (err E n (D.lev q))
  /-- Partial sums at the initial level. -/
  scarce : ∀ q ∈ D.need, q ∈ D.rare → D.lev q = 0 ∧ D.pivot q = none ∧
    ∀ W : Finset V, (#W : ℝ) ≤ n ^ᵣ (54 * E.s₀) → ∃ J ⊆ D.ent q, (#J : ℝ) ≤ n ^ᵣ (36 * E.s₀) ∧
      (∀ e ∈ J, Disjoint (T.A e) W) ∧ (J : Set Cell).PairwiseDisjoint T.A ∧
      ∑ e ∈ J, D.val T q e - D.val T q q ∈ T.gauge.ball (err E n 0)
  pivot_marks : ∀ q ∈ D.need, ∀ u ∈ D.own q, u ∉ T.marks
  pivot_init : ∀ q ∈ D.need, ∀ u ∈ D.own q, ∀ e ∈ D.init, u ∉ T.A e
  pivot_two : ∀ u, #{q ∈ D.need | u ∈ D.own q} ≤ 2
  pivot_double : (#{u | 2 ≤ #{q ∈ D.need | u ∈ D.own q}} : ℝ) ≤ n ^ᵣ (E.s₀ / 2)
  dup : (#{v | v ∉ T.X ∧ ∀ k, (D.place v k).isSome} : ℝ) ≤ n ^ᵣ (E.s m - E.b / 2)
  charge : ∑ v with (∃ q ∈ D.need, v ∈ D.own q) ∨ ∃ k, (D.place v k).isSome, T.c v ≤ n ^ᵣ (-E.b / 2)

/-- The roles of `X₀`, filled at the end, off any list of letters which is given after the kept demands and is disjoint from `X₀`. This
last condition is necessary, since each letter of `X₀` has degree two in `P`. -/
structure Request.Initial (D : Request V Cell) (T : Site V Cell G) (E : Exps) (n : ℕ) : Prop where
  kept_sub : D.kept ⊆ D.init
  kept_card : #D.kept ≤ 3
  fill : ∀ W : Finset V, (#W : ℝ) ≤ n ^ᵣ 0.35 → Disjoint W T.X₀ → (∀ e ∈ D.kept, Disjoint (T.A e) W) →
    ∃ P : Finset Cell, D.kept ⊆ P ∧ Disjoint P T.C ∧ (∀ v ∈ T.X₀, T.deg P v = 2) ∧ (∀ v ∉ T.X₀, T.deg P v ≤ 1) ∧
      (∀ e ∈ P, e ∉ D.kept → Disjoint (T.A e) W) ∧
      (∀ e ∈ P, ∀ v ∈ T.A e, v ∉ T.X₀ → v ∉ T.marks ∧ T.c v ≤ n ^ᵣ (-0.46)) ∧
      (#P : ℝ) ≤ n ^ᵣ (0.44 + 2 * E.Δ) ∧
      ∑ e ∈ P, T.sig e - ∑ e ∈ D.init, T.sig e ∈ T.gauge.ball (n ^ᵣ (-1 - 2 * E.Δ))

/-- **Output.** The cells `P` replace the cells `O`, with degrees at most two and two on `X`, few other letters of degree two,
a small charge and a small error of signature. -/
structure IsPatch (T : Site V Cell G) (O : Finset Cell) (E : Exps) (n m : ℕ) (P : Finset Cell) : Prop where
  disjoint : Disjoint P T.C
  card : (#P : ℝ) ≤ n ^ᵣ 0.45
  deg_le : ∀ v, T.deg P v ≤ 2
  deg_X : ∀ v ∈ T.X, T.deg P v = 2
  full : (#{v | v ∉ T.X ∧ T.deg P v = 2} : ℝ) ≤ n ^ᵣ (E.s m - E.b / 10)
  charge : ∑ v with v ∉ T.X ∧ 0 < T.deg P v, T.c v ≤ n ^ᵣ (-E.b / 30)
  signature : ∑ e ∈ P, T.sig e - ∑ e ∈ O, T.sig e ∈ T.gauge.ball (n ^ᵣ (-1 - E.b / 30))

end

end Duplex.Patch
