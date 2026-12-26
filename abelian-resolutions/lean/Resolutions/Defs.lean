module

public import Resolutions.Statement
public import Groups.Steps

/-!
# Definitions for the proof of Theorem B

Section numbers are those of the article `abelian-resolutions`, for `k = 3`, one kind of points, `H = W` and `φ = id`. The points are the
elements of `V ⊆ W`; `n = |W|`; the number of classes is `|ι| = n / 2 + O(K)`. The parameters `tt`, `pp`, `bb`, `qq` (`t = n^(-a)`,
`p = t⁴`, `β = t²⁰`, `q = n^(-a/13)`), `Small`, `Signs`, `Forbidden`, `Rect` and the lists of rectangles are those of `Groups`.
-/

@[expose] public section

namespace Resolutions

open Finset

variable {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]

/-- The hypotheses of Theorem B except for the sums. -/
structure Setting (K : ℕ) (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) : Prop where
  sys : ZeroSumSystem K V E
  gaps : Gaps K V E U
  three : ∀ i, 3 ∣ (V \ U i).card

/-- Each point lies on at most one block. -/
def Matching {W : Type} [DecidableEq W] (Q : Finset (Finset W)) : Prop := ∀ v, deg Q v ≤ 1

/-! ## The random sets (section 3) -/

/-- `E₀`: reserved blocks. `R i`: the points which the class `i` may leave uncovered before the corrections. `T i`: the points which the
prepared blocks cover twice. -/
structure Draw (W ι : Type) where
  E₀ : Finset (Finset W)
  R : ι → Finset W
  T : ι → Finset W

namespace Draw

variable (d : Draw W ι)

structure Valid (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) : Prop where
  blocks : d.E₀ ⊆ E
  R_sub : ∀ i, d.R i ⊆ V \ U i
  T_sub : ∀ i, d.T i ⊆ V \ U i
  disj : ∀ i, Disjoint (d.R i) (d.T i)

/-- For each point, the numbers of reserved blocks and of reserved places agree up to `n^(2/3)`. -/
structure Sizes (a : ℝ) (V : Finset W) : Prop where
  blocks : ∀ v ∈ V, |(deg d.E₀ v : ℝ) - Groups.pp a (Fintype.card W) * Fintype.card ι| ≤ (Fintype.card W : ℝ) ^ (2 / 3 : ℝ)
  points : ∀ v ∈ V, |((univ.filter fun i => v ∈ d.R i).card : ℝ) - (univ.filter fun i => v ∈ d.T i).card -
    Groups.pp a (Fintype.card W) * Fintype.card ι| ≤ (Fintype.card W : ℝ) ^ (2 / 3 : ℝ)
  le_class : ∀ i, ((d.R i ∪ d.T i).card : ℝ) ≤ 6 * Groups.tt a (Fintype.card W) * Fintype.card W
  le_point : ∀ v, ((univ.filter fun i => v ∈ d.R i ∪ d.T i).card : ℝ) ≤ 6 * Groups.tt a (Fintype.card W) * Fintype.card W

/-- Lemma 3.1 (a), (b): many choices for the greedy assignment. `pt e` is the designated point of `e`, `R₁ i` a part of `R i`. -/
structure Rich (a : ℝ) (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) (pt : Finset W → W) (R₁ : ι → Finset W) : Prop where
  sub : ∀ i, R₁ i ⊆ d.R i
  first : ∀ i, ∀ v ∈ V \ U i, Groups.tt a (Fintype.card W) ^ 6 * Fintype.card W / 100 ≤
    ((d.E₀.filter fun e => v ∈ e ∧ pt e = v ∧ e.erase v ⊆ R₁ i).card : ℝ)
  second : ∀ e ∈ E, Groups.tt a (Fintype.card W) ^ 3 * Fintype.card W / 100 ≤
    ((univ.filter fun i => e ⊆ d.R i \ R₁ i).card : ℝ)

/-- What remains: the blocks `Eh` and, for each class, the free points `Vh i`. -/
structure Rest (a : ℝ) (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) (Eh : Finset (Finset W)) (Vh : ι → Finset W) :
    Prop where
  blocks : d.E₀ ⊆ Eh ∧ Eh ⊆ E
  points : ∀ i, d.R i ⊆ Vh i ∧ Vh i ⊆ V \ U i
  excess_class : ∀ i, ((Vh i \ d.R i).card : ℝ) ≤ Groups.bb a (Fintype.card W) * Fintype.card W
  excess_point : ∀ v, ((univ.filter fun i => v ∈ Vh i \ d.R i).card : ℝ) ≤ Groups.bb a (Fintype.card W) * Fintype.card W
  exact : ∀ v, deg Eh v + (univ.filter fun i => v ∈ d.T i).card = (univ.filter fun i => v ∈ Vh i).card

/-- **Closing** (Proposition 3.2): every rest can be assigned; only points of `R i` may stay uncovered. Nothing is said about the number
of blocks of a class. -/
def Closing (a : ℝ) (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) : Prop :=
  ∀ Eh Vh, d.Rest a V E U Eh Vh → ∃ F : ι → Finset (Finset W), (∀ e, e ∈ Eh ↔ ∃ i, e ∈ F i) ∧
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ (∀ i, Matching (F i)) ∧ (∀ i, ∀ v ∉ Vh i, deg (F i) v = 0) ∧
    ∀ i, ∀ v ∈ Vh i \ d.R i, deg (F i) v = 1

/-- The support and the signs of the defects: `+` on `T i`, `-` on `R i`. -/
def sg (p : ι × W) : ℤ := if p.2 ∈ d.T p.1 then 1 else if p.2 ∈ d.R p.1 then -1 else 0

end Draw

/-! ## Tables of defects, moves and balanced operations (section 5) -/

/-- A table of defects: the sum is zero in each column, divisible by `3` in each row, and zero for the labels of each row. -/
structure Defect (sg D : ι × W → ℤ) : Prop where
  carried : Groups.Carried sg D
  col : ∀ v, ∑ i, D (i, v) = 0
  row : ∀ i, ∃ δ : ℤ, ∑ v, D (i, v) = 3 * δ
  label : ∀ i, ∑ v, D (i, v) • v = 0

/-- A table of defects whose row sums are zero. -/
structure Defect₀ (sg D : ι × W → ℤ) : Prop where
  carried : Groups.Carried sg D
  col : ∀ v, ∑ i, D (i, v) = 0
  row : ∀ i, ∑ v, D (i, v) = 0
  label : ∀ i, ∑ v, D (i, v) • v = 0

/-- `((i, j), e)`: the block `e` is moved from the class `i` to the class `j`. The matrix is `(e_i - e_j) (∑_{x ∈ e} e_x)ᵀ`. -/
abbrev Move (W ι : Type) := (ι × ι) × Finset W

namespace Move

def Pos {W ι : Type} (m : Move W ι) (p : ι × W) : Prop := p.1 = m.1.1 ∧ p.2 ∈ m.2
def Neg {W ι : Type} (m : Move W ι) (p : ι × W) : Prop := p.1 = m.1.2 ∧ p.2 ∈ m.2

instance (m : Move W ι) (p : ι × W) : Decidable (m.Pos p) := by unfold Pos; infer_instance
instance (m : Move W ι) (p : ι × W) : Decidable (m.Neg p) := by unfold Neg; infer_instance

def ent (m : Move W ι) (p : ι × W) : ℤ :=
  ((if p.1 = m.1.1 then 1 else 0) - if p.1 = m.1.2 then 1 else 0) * if p.2 ∈ m.2 then 1 else 0

end Move

/-- Two indices and a set of pairs of points `(x, y)`: the matrix `(e_i - e_j) (∑ (e_x - e_y))ᵀ`. -/
abbrev Op (W ι : Type) := (ι × ι) × Finset (W × W)

namespace Op

def Pos {W ι : Type} (o : Op W ι) (p : ι × W) : Prop := ∃ q ∈ o.2, p = (o.1.1, q.1) ∨ p = (o.1.2, q.2)
def Neg {W ι : Type} (o : Op W ι) (p : ι × W) : Prop := ∃ q ∈ o.2, p = (o.1.1, q.2) ∨ p = (o.1.2, q.1)

instance (o : Op W ι) (p : ι × W) : Decidable (o.Pos p) := by unfold Pos; infer_instance
instance (o : Op W ι) (p : ι × W) : Decidable (o.Neg p) := by unfold Neg; infer_instance

def ent (o : Op W ι) (p : ι × W) : ℤ :=
  ((if p.1 = o.1.1 then 1 else 0) - if p.1 = o.1.2 then 1 else 0) *
    ∑ q ∈ o.2, ((if p.2 = q.1 then 1 else 0) - if p.2 = q.2 then 1 else 0)

def Rows {W ι : Type} (o : Op W ι) (i j : ι) : Prop := o.1 = (i, j) ∨ o.1 = (j, i)

instance (o : Op W ι) (i j : ι) : Decidable (o.Rows i j) := by unfold Rows; infer_instance

/-- Two indices; at most `k` pairs of points of `V`, all the points being different; the labels cancel. -/
structure Ok (o : Op W ι) (V : Finset W) (k : ℝ) : Prop where
  ne : o.1.1 ≠ o.1.2
  mem : ∀ q ∈ o.2, q.1 ∈ V ∧ q.2 ∈ V
  diff : ∀ q ∈ o.2, q.1 ≠ q.2
  diff' : ∀ q ∈ o.2, ∀ q' ∈ o.2, q ≠ q' → q.1 ≠ q'.1 ∧ q.1 ≠ q'.2 ∧ q.2 ≠ q'.2
  label : ∑ q ∈ o.2, (q.1 - q.2) = 0
  size : (o.2.card : ℝ) ≤ k

end Op

/-- **Balanced operations** which generate all the tables of defects with row sums zero. `m`: the number of used places of a line. -/
structure OpList (V : Finset W) (sg : ι × W → ℤ) (Φ : Finset (ι × W)) (k C m : ℝ) (l : Finset (Op W ι)) : Prop where
  ok : ∀ o ∈ l, o.Ok V k
  sign : ∀ o ∈ l, ∀ p, (o.Pos p → sg p ≠ -1 ∧ p ∉ Φ) ∧ (o.Neg p → sg p ≠ 1 ∧ p ∉ Φ)
  mult : ∀ p, ((l.filter fun o => o.Pos p ∨ o.Neg p).card : ℝ) ≤ C
  partner : ∀ p j, (l.filter fun o => o.Pos p ∧ o.Rows p.1 j).card ≤ 1
  row : ∀ i, ((univ.filter fun v => ∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v)).card : ℝ) ≤ m
  col : ∀ v, ((univ.filter fun i => ∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v)).card : ℝ) ≤ m

/-- **Moves** of different blocks outside `Ψ`, each place being used by at most one of them. -/
structure MoveList (E Ψ : Finset (Finset W)) (sg : ι × W → ℤ) (Φ : Finset (ι × W)) (m : ℝ) (mv : Finset (Move W ι)) : Prop where
  ne : ∀ x ∈ mv, x.1.1 ≠ x.1.2
  block : ∀ x ∈ mv, x.2 ∈ E ∧ x.2 ∉ Ψ
  inj : ∀ x ∈ mv, ∀ y ∈ mv, x.2 = y.2 → x = y
  out : ∀ x ∈ mv, ∀ p, x.Pos p ∨ x.Neg p → sg p = 0 ∧ p ∉ Φ
  one : ∀ x ∈ mv, ∀ y ∈ mv, ∀ p, (x.Pos p ∨ x.Neg p) → (y.Pos p ∨ y.Neg p) → x = y
  row : ∀ i, ((univ.filter fun v => ∃ x ∈ mv, x.Pos (i, v) ∨ x.Neg (i, v)).card : ℝ) ≤ m
  col : ∀ v, ((univ.filter fun i => ∃ x ∈ mv, x.Pos (i, v) ∨ x.Neg (i, v)).card : ℝ) ≤ m

/-- **The list of corrections** (Theorem 5.2): moves and balanced operations. -/
structure Corrections (V : Finset W) (E Ψ : Finset (Finset W)) (sg : ι × W → ℤ) (Φ : Finset (ι × W)) (k C m : ℝ)
    (mv : Finset (Move W ι)) (l : Finset (Op W ι)) : Prop where
  moves : MoveList E Ψ sg Φ m mv
  ops : OpList V sg Φ k C m l
  apart : ∀ x ∈ mv, ∀ o ∈ l, ∀ p, (x.Pos p → ¬o.Pos p) ∧ (x.Neg p → ¬o.Neg p)
  gen : ∀ D, Defect sg D → ∃ Q ⊆ mv, ∃ S ⊆ l,
    (∀ p, (Q.filter fun x => x.Pos p).card + (S.filter fun o => o.Pos p).card ≤ 1 ∧
      (Q.filter fun x => x.Neg p).card + (S.filter fun o => o.Neg p).card ≤ 1) ∧
    ∀ p, ∑ x ∈ Q, x.ent p + ∑ o ∈ S, o.ent p = D p

/-! ## The interface of the exchanges (hypothesis (X), section 8.2) -/

section Exchanges

variable {k : ℕ} (x y : Fin k → W) (e f : Fin k → Finset W)

/-- A point of one of the initial blocks. -/
def Imposed (v : W) : Prop := ∃ l, v ∈ e l ∨ v ∈ f l

instance (v : W) : Decidable (Imposed e f v) := by unfold Imposed; infer_instance

/-- The initial blocks are disjoint blocks of `E`; `x l ∈ e l`, `y l ∈ f l`; the labels cancel. -/
structure Initial (E : Finset (Finset W)) : Prop where
  block : ∀ l, e l ∈ E ∧ f l ∈ E
  mem : ∀ l, x l ∈ e l ∧ y l ∈ f l
  ee : ∀ l l', l ≠ l' → Disjoint (e l) (e l')
  ff : ∀ l l', l ≠ l' → Disjoint (f l) (f l')
  ef : ∀ l l', Disjoint (e l) (f l')
  label : ∑ l, (x l - y l) = 0

/-- `(O, I)` realises the operation: `{e_l} ∪ I` and `{f_l} ∪ O` are matchings; the first one covers the points `x_l` instead of the
`y_l`. -/
structure Realises (E O I : Finset (Finset W)) : Prop where
  blocks : O ∪ I ⊆ E
  disj : Disjoint O I
  fresh : ∀ l, e l ∉ O ∪ I ∧ f l ∉ O ∪ I
  left : Matching (univ.image e ∪ I)
  right : Matching (univ.image f ∪ O)
  degrees : ∀ v, (deg (univ.image e ∪ I) v : ℤ) - deg (univ.image f ∪ O) v =
    ∑ l, ((if v = x l then 1 else 0) - if v = y l then 1 else 0)

end Exchanges

/-- **Interface of the exchanges.** Every operation with at most `Ck log n` pairs and given initial blocks is realised at random by at
most `C (log n)²` blocks; a point which is not imposed, or a block, is used with probability at most `C (log n)² / n`, and a block
without imposed point with probability at most `C (log n)² / n²`. -/
def HasExchanges (E : Finset (Finset W)) (Ck C : ℝ) : Prop :=
  ∀ (k : ℕ) (x y : Fin k → W) (e f : Fin k → Finset W), (k : ℝ) ≤ Ck * Real.log (Fintype.card W) → Initial x y e f E →
    ∃ μ : Finset (Finset W) × Finset (Finset W) → ℝ, (∀ o, 0 ≤ μ o) ∧ ∑ o, μ o = 1 ∧
      (∀ o, μ o ≠ 0 → Realises x y e f E o.1 o.2 ∧ ((o.1 ∪ o.2).card : ℝ) ≤ C * Real.log (Fintype.card W) ^ 2) ∧
      (∀ v, ¬Imposed e f v → ∑ o ∈ univ.filter (fun o => deg (o.1 ∪ o.2) v ≠ 0), μ o ≤
        C * Real.log (Fintype.card W) ^ 2 / Fintype.card W) ∧
      (∀ t, ∑ o ∈ univ.filter (fun o => t ∈ o.1 ∪ o.2), μ o ≤ C * Real.log (Fintype.card W) ^ 2 / Fintype.card W) ∧
      ∀ t, (∀ v ∈ t, ¬Imposed e f v) →
        ∑ o ∈ univ.filter (fun o => t ∈ o.1 ∪ o.2), μ o ≤ C * Real.log (Fintype.card W) ^ 2 / (Fintype.card W : ℝ) ^ 2

/-! ## The prepared blocks (section 6) -/

/-- The sets `P i`: degree `2` on `T i`, `0` on `R i` and on the gaps, at most `1` elsewhere; every table of defects can be removed by
redistributing their blocks. -/
structure Installed (a C : ℝ) (E : Finset (Finset W)) (U : ι → Finset W) (d : Draw W ι) (P : ι → Finset (Finset W)) : Prop where
  blocks : ∀ i, P i ⊆ E \ d.E₀
  disj : ∀ i j, i ≠ j → Disjoint (P i) (P j)
  zero : ∀ i v, v ∈ U i ∨ v ∈ d.R i → deg (P i) v = 0
  two : ∀ i, ∀ v ∈ d.T i, deg (P i) v = 2
  one : ∀ i v, v ∉ d.T i → deg (P i) v ≤ 1
  size_class : ∀ i, ((P i).card : ℝ) ≤ C * Real.sqrt (Groups.qq a (Fintype.card W)) * Fintype.card W
  size_point : ∀ v, ((∑ i, deg (P i) v : ℕ) : ℝ) ≤ C * Real.sqrt (Groups.qq a (Fintype.card W)) * Fintype.card W
  swap : ∀ D, Defect d.sg D → ∃ P' : ι → Finset (Finset W), (∀ i j, i ≠ j → Disjoint (P' i) (P' j)) ∧
    univ.biUnion P' = univ.biUnion P ∧ ∀ i v, (deg (P' i) v : ℤ) = deg (P i) v - D (i, v)

/-! ## The assignment hypergraph (section 4) -/

/-- The resources: the blocks, and the pairs (index, point). -/
abbrev Res (E : Finset (Finset W)) (ι : Type) := {e // e ∈ E} ⊕ (ι × W)

/-- The assignment `(i, e)` uses the block `e` and the pairs `(i, v)`, `v ∈ e`. -/
def Inc {E : Finset (Finset W)} (f : ι × {e // e ∈ E}) : Res E ι → Prop
  | .inl e => e = f.2
  | .inr p => p.1 = f.1 ∧ p.2 ∈ f.2.1

instance {E : Finset (Finset W)} (f : ι × {e // e ∈ E}) (u : Res E ι) : Decidable (Inc f u) := by
  rcases u with u | u <;> unfold Inc <;> infer_instance

/-! ## The upper bound (section 2.3) -/

/-- Each class is a matching, and each point is missed by at most `K` classes; the missed points are not prescribed. -/
def IsPacking (K : ℕ) (V : Finset W) (E : Finset (Finset W)) (f : {e // e ∈ E} → ι) : Prop :=
  (∀ t t' : {e // e ∈ E}, t ≠ t' → f t = f t' → Disjoint t.1 t'.1) ∧
    ∀ v ∈ V, (univ.filter fun i => ∀ t : {e // e ∈ E}, f t = i → v ∉ t.1).card ≤ K

end Resolutions
