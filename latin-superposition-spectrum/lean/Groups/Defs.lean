module

public import Groups.Statement

/-!
# Common definitions

* `Model`: a Latin square `L` on `α` with labels `π : α → H` in a finite abelian group, additive on the cells, each label being
  used equally often. For an abelian group `H = G`; for a group `H` is the abelianization. All the steps are about models.
* names, degrees, matchings; the setting `(E, U)` of the completion theorem;
* parameters: `a` is symbolic everywhere, `Small a` is the only assumption;
* rectangles, balanced operations, clean sublists;
* `HasPaths`: the interface of the paths. It is the only place where the group matters.
-/

@[expose] public section

namespace Groups

open Finset

/-! ## Labelled Latin squares -/

structure Model where
  α : Type
  H : Type
  [fα : Fintype α]
  [dα : DecidableEq α]
  [gH : AddCommGroup H]
  [fH : Fintype H]
  [dH : DecidableEq H]
  L : α → α → α
  π : α → H
  row : ∀ x, Function.Bijective (L x)
  col : ∀ y, Function.Bijective fun x => L x y
  hom : ∀ x y, π (L x y) = π x + π y
  fib : ∀ h, (univ.filter fun x => π x = h).card * Fintype.card H = Fintype.card α

attribute [instance] Model.fα Model.dα Model.gH Model.fH Model.dH

/-- The table of a finite abelian group, each element being its own label. -/
@[reducible] def abModel (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] : Model where
  α := G
  H := G
  L := fun x y => x + y
  π := id
  row x := (Equiv.addLeft x).bijective
  col y := (Equiv.addRight y).bijective
  hom _ _ := rfl
  fib h := by simp [filter_eq']

namespace Model

variable (M : Model)

abbrev Cell := M.α × M.α
abbrev Nam := Name M.α

/-- The order. -/
abbrev n : ℕ := Fintype.card M.α

/-- The names of a cell: row, column, symbol. -/
abbrev na (e : M.Cell) : Fin 3 → M.α := nm M.L e

/-- The number of cells of `Q` which contain the name `v`. -/
def deg (Q : Finset M.Cell) (v : M.Nam) : ℕ := (Q.filter fun e => M.na e v.1 = v.2).card

/-- No name belongs to two cells: a partial transversal. -/
def Matching (Q : Finset M.Cell) : Prop := ∀ v, M.deg Q v ≤ 1

/-- The label of a name, with the sign `-` for the symbols. -/
def lab (v : M.Nam) : M.H := if v.1 = 2 then -M.π v.2 else M.π v.2

/-- The sum of the labels of all the elements. -/
def sigma : M.H := ∑ x, M.π x

end Model

/-! ## The setting of the completion theorem -/

/-- The numerical conditions, for finite sets. -/
structure Setting (M : Model) {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (E : Finset M.Cell) (U : ι → Finset M.Nam) :
    Prop where
  card : Fintype.card ι = M.n
  name : ∀ v, M.deg Eᶜ v = (univ.filter fun i => v ∈ U i).card
  name_le : ∀ v, M.deg Eᶜ v ≤ K
  kind : ∀ i k, ((U i).filter fun v => v.1 = k).card = ((U i).filter fun v => v.1 = 0).card
  kind_le : ∀ i, ((U i).filter fun v => v.1 = 0).card ≤ K

/-- The signed sum of the labels of the absent names is `σ`. -/
def Balanced (M : Model) {ι : Type} (U : ι → Finset M.Nam) : Prop := ∀ i, ∑ v ∈ U i, M.lab v = M.sigma

/-! ## Parameters -/

def Small (a : ℝ) : Prop := 0 < a ∧ a ≤ 1 / 10 ^ 7

section Parameters

variable (a : ℝ) (n : ℕ)

/-- `t = n^(-a)`: the density of the vertices covered twice. -/
noncomputable def tt : ℝ := (n : ℝ) ^ (-a)

/-- `p = t⁴`: the density of the reserved cells and symbols. -/
noncomputable def pp : ℝ := tt a n ^ 4

/-- `β = t²⁰`: the proportion of what the greedy procedure leaves over. -/
noncomputable def bb : ℝ := tt a n ^ 20

/-- `q = n^(-a/13)`: the density of the corrections. -/
noncomputable def qq : ℝ := (n : ℝ) ^ (-(a / 13))

end Parameters

/-! ## The random sets -/

/-- `E₀`: reserved cells. `R i`: reserved names of the class `i` (the symbols `C i` and the vertices `R i` of the article).
`T i`: vertices which the corrections cover twice. -/
structure Draw (M : Model) (ι : Type) where
  E₀ : Finset M.Cell
  R : ι → Finset M.Nam
  T : ι → Finset M.Nam

section Draws

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

structure Draw.Valid (d : Draw M ι) (E : Finset M.Cell) (U : ι → Finset M.Nam) : Prop where
  cells : d.E₀ ⊆ E
  R_out : ∀ i, Disjoint (d.R i) (U i)
  T_out : ∀ i, Disjoint (d.T i) (U i)
  disj : ∀ i, Disjoint (d.R i) (d.T i)
  vert : ∀ i, ∀ v ∈ d.T i, v.1 ≠ 2

/-- The sizes. The numbers of reserved cells and of reserved places agree up to `n^(2/3)`, for each name and for each class. -/
structure Draw.Sizes (d : Draw M ι) (a : ℝ) : Prop where
  cells : ∀ v, |(M.deg d.E₀ v : ℝ) - pp a M.n * M.n| ≤ (M.n : ℝ) ^ (2 / 3 : ℝ)
  names : ∀ v, |((univ.filter fun i => v ∈ d.R i).card : ℝ) - (univ.filter fun i => v ∈ d.T i).card - pp a M.n * M.n| ≤
    (M.n : ℝ) ^ (2 / 3 : ℝ)
  classes : ∀ i k, |(((d.R i).filter fun v => v.1 = k).card : ℝ) - ((d.T i).filter fun v => v.1 = k).card - pp a M.n * M.n| ≤
    (M.n : ℝ) ^ (2 / 3 : ℝ)
  le_class : ∀ i, ((d.R i ∪ d.T i).card : ℝ) ≤ 6 * tt a M.n * M.n
  le_name : ∀ v, ((univ.filter fun i => v ∈ d.R i ∪ d.T i).card : ℝ) ≤ 6 * tt a M.n * M.n

/-- What remains: the cells `Eh` and, for each class, the free names `Vh i`. -/
structure Draw.Rest (d : Draw M ι) (a : ℝ) (E : Finset M.Cell) (U : ι → Finset M.Nam) (Eh : Finset M.Cell)
    (Vh : ι → Finset M.Nam) : Prop where
  cells : d.E₀ ⊆ Eh ∧ Eh ⊆ E
  names : ∀ i, d.R i ⊆ Vh i ∧ Disjoint (Vh i) (U i)
  excess_class : ∀ i, ((Vh i \ d.R i).card : ℝ) ≤ 2 * (bb a M.n * M.n)
  excess_name : ∀ v, ((univ.filter fun i => v ∈ Vh i \ d.R i).card : ℝ) ≤ bb a M.n * M.n
  exact : ∀ v, (M.deg Eh v : ℤ) = (univ.filter fun i => v ∈ Vh i).card - (univ.filter fun i => v ∈ d.T i).card

/-- **The property of the random sets** (closing): every rest can be assigned; the class `i` receives each free symbol once, each
free vertex outside `R i` once, and each vertex of `R i` at most once. -/
def Draw.Closing (d : Draw M ι) (a : ℝ) (E : Finset M.Cell) (U : ι → Finset M.Nam) : Prop :=
  ∀ Eh Vh, d.Rest a E U Eh Vh → ∃ F : ι → Finset M.Cell, (∀ e, e ∈ Eh ↔ ∃ i, e ∈ F i) ∧
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ (∀ i, M.Matching (F i)) ∧ (∀ i v, v ∉ Vh i → M.deg (F i) v = 0) ∧
    ∀ i, ∀ v ∈ Vh i, v ∉ d.R i ∨ v.1 = 2 → M.deg (F i) v = 1

end Draws

/-! ## Rectangles -/

section Rectangles

variable {J X : Type} [DecidableEq J] [DecidableEq X]

/-- `((i, x), (j, y))` stands for the matrix `(e_i - e_j)(e_x - e_y)ᵀ`. -/
abbrev Rect (J X : Type) := (J × X) × (J × X)

namespace Rect

/-- The places used positively: `(i, x)` and `(j, y)`. -/
def Pos (r : Rect J X) (p : J × X) : Prop := p = r.1 ∨ p = r.2

/-- The places used negatively: `(i, y)` and `(j, x)`. -/
def Neg (r : Rect J X) (p : J × X) : Prop := p = (r.1.1, r.2.2) ∨ p = (r.2.1, r.1.2)

instance (r : Rect J X) (p : J × X) : Decidable (r.Pos p) := by unfold Pos; infer_instance
instance (r : Rect J X) (p : J × X) : Decidable (r.Neg p) := by unfold Neg; infer_instance

/-- Two different rows and two different columns. -/
def Ok (r : Rect J X) : Prop := r.1.1 ≠ r.2.1 ∧ r.1.2 ≠ r.2.2

/-- The entries of the matrix. -/
def ent (r : Rect J X) (p : J × X) : ℤ :=
  ((if p.1 = r.1.1 then 1 else 0) - if p.1 = r.2.1 then 1 else 0) *
    ((if p.2 = r.1.2 then 1 else 0) - if p.2 = r.2.2 then 1 else 0)

/-- The two rows of `r` are `i` and `j`. -/
def Rows (r : Rect J X) (i j : J) : Prop := (r.1.1 = i ∧ r.2.1 = j) ∨ (r.1.1 = j ∧ r.2.1 = i)

instance (r : Rect J X) (i j : J) : Decidable (r.Rows i j) := by unfold Rows; infer_instance

end Rect

/-- Each place is used at most once positively and at most once negatively. -/
def Clean (S : Finset (Rect J X)) : Prop :=
  ∀ p, (S.filter fun r => r.Pos p).card ≤ 1 ∧ (S.filter fun r => r.Neg p).card ≤ 1

/-- `D` is the sum of a clean sublist of `l`. -/
def Gen (l : Finset (Rect J X)) (D : J × X → ℤ) : Prop := ∃ S ⊆ l, Clean S ∧ ∀ p, ∑ r ∈ S, r.ent p = D p

/-- The number of rectangles of `l` which use the place `p`. -/
def uses (l : Finset (Rect J X)) (p : J × X) : ℕ := (l.filter fun r => r.Pos p ∨ r.Neg p).card

/-- The number of rectangles with the row `i`. -/
def rowUses (l : Finset (Rect J X)) (i : J) : ℕ := (l.filter fun r => r.1.1 = i ∨ r.2.1 = i).card

/-- The number of rectangles with the column `x`. -/
def colUses (l : Finset (Rect J X)) (x : X) : ℕ := (l.filter fun r => r.1.2 = x ∨ r.2.2 = x).card

/-- The support and the signs are given by `sg`, with values in `{-1, 0, 1}`. -/
def Carried (sg D : J × X → ℤ) : Prop := ∀ p, D p = 0 ∨ D p = sg p

/-- All row sums and column sums are zero. -/
def ZeroMargins [Fintype J] [Fintype X] (D : J × X → ℤ) : Prop := (∀ i, ∑ x, D (i, x) = 0) ∧ ∀ x, ∑ i, D (i, x) = 0

/-- `D` on the real places, zero on the formal rows and columns. -/
def ext {F Y : Type} (D : J × X → ℤ) : (J ⊕ F) × (X ⊕ Y) → ℤ
  | (.inl i, .inl x) => D (i, x)
  | _ => 0

end Rectangles

/-! ## Balanced operations -/

section Operations

variable (M : Model) (ι : Type) [DecidableEq ι]

/-- Two indices and a set of pairs of vertices `(x, y)`: the matrix `(e_i - e_j) (∑ (e_x - e_y))ᵀ`. -/
abbrev Op := (ι × ι) × Finset (M.Nam × M.Nam)

namespace Op

variable {M ι}

def Pos (o : Op M ι) (p : ι × M.Nam) : Prop := ∃ q ∈ o.2, p = (o.1.1, q.1) ∨ p = (o.1.2, q.2)

def Neg (o : Op M ι) (p : ι × M.Nam) : Prop := ∃ q ∈ o.2, p = (o.1.1, q.2) ∨ p = (o.1.2, q.1)

instance (o : Op M ι) (p : ι × M.Nam) : Decidable (o.Pos p) := by unfold Pos; infer_instance
instance (o : Op M ι) (p : ι × M.Nam) : Decidable (o.Neg p) := by unfold Neg; infer_instance

/-- The entries of the matrix. -/
def ent (o : Op M ι) (p : ι × M.Nam) : ℤ :=
  ((if p.1 = o.1.1 then 1 else 0) - if p.1 = o.1.2 then 1 else 0) *
    ∑ q ∈ o.2, ((if p.2 = q.1 then 1 else 0) - if p.2 = q.2 then 1 else 0)

def Rows (o : Op M ι) (i j : ι) : Prop := o.1 = (i, j) ∨ o.1 = (j, i)

instance (o : Op M ι) (i j : ι) : Decidable (o.Rows i j) := by unfold Rows; infer_instance

/-- Two indices; at most `k` pairs of vertices of the same side, all the vertices being different; the labels cancel. -/
structure Ok (o : Op M ι) (k : ℝ) : Prop where
  ne : o.1.1 ≠ o.1.2
  side : ∀ q ∈ o.2, q.1.1 = q.2.1 ∧ q.1.1 ≠ 2
  diff : ∀ q ∈ o.2, q.1 ≠ q.2
  diff' : ∀ q ∈ o.2, ∀ q' ∈ o.2, q ≠ q' → q.1 ≠ q'.1 ∧ q.1 ≠ q'.2 ∧ q.2 ≠ q'.2
  label : ∑ q ∈ o.2, (M.π q.1.2 - M.π q.2.2) = 0
  size : (o.2.card : ℝ) ≤ k

end Op

variable {M ι}

def OpClean (S : Finset (Op M ι)) : Prop :=
  ∀ p, (S.filter fun o => o.Pos p).card ≤ 1 ∧ (S.filter fun o => o.Neg p).card ≤ 1

def OpGen (l : Finset (Op M ι)) (D : ι × M.Nam → ℤ) : Prop := ∃ S ⊆ l, OpClean S ∧ ∀ p, ∑ o ∈ S, o.ent p = D p

/-- A table of defects with given support and signs: zero sums for each vertex, for each index on each side, and for the labels
of each index. -/
structure Defect [Fintype ι] (sg D : ι × M.Nam → ℤ) : Prop where
  carried : Carried sg D
  vert : ∀ i x, D (i, (2, x)) = 0
  col : ∀ v, ∑ i, D (i, v) = 0
  row : ∀ i k, ∑ x, D (i, (k, x)) = 0
  label : ∀ i, ∑ v : M.Nam, D (i, v) • M.π v.2 = 0

/-- The support and the signs of the defects of a draw: `+` on `T i`, `-` on the vertices of `R i`. -/
def Draw.sg (d : Draw M ι) (p : ι × M.Nam) : ℤ :=
  if p.2 ∈ d.T p.1 then 1 else if p.2 ∈ d.R p.1 ∧ p.2.1 ≠ 2 then -1 else 0

end Operations

/-! ## The interface of the paths -/

section Paths

variable (M : Model)

/-- The names of the given cells which are not on the side `s l`: the ends `u, v` of the paths and the symbols `a, d`. -/
def Imposed {k : ℕ} (e f : Fin k → M.Cell) (s : Fin k → Fin 3) (v : M.Nam) : Prop :=
  ∃ l, v.1 ≠ s l ∧ (M.na (e l) v.1 = v.2 ∨ M.na (f l) v.1 = v.2)

/-- `(O, I)` realises the operation: `{e_l} ∪ I` and `{f_l} ∪ O` are partial transversals with the same symbols; the first one
covers the vertices `x_l` instead of the `y_l`. Here `x_l`, `y_l` are the vertices of `e_l`, `f_l` on the side `s l`. -/
structure Realises {k : ℕ} (e f : Fin k → M.Cell) (s : Fin k → Fin 3) (O I : Finset M.Cell) : Prop where
  disj : Disjoint O I
  fresh : ∀ l, e l ∉ O ∪ I ∧ f l ∉ O ∪ I
  left : M.Matching (univ.image e ∪ I)
  right : M.Matching (univ.image f ∪ O)
  degrees : ∀ v, (M.deg (univ.image e ∪ I) v : ℤ) - M.deg (univ.image f ∪ O) v =
    ∑ l, ((if v = (s l, M.na (e l) (s l)) then 1 else 0) - if v = (s l, M.na (f l) (s l)) then 1 else 0)

/-- **Interface of the paths.** Every operation with at most `Ck log n` pairs, with initial cells `e_l`, `f_l`, is realised at
random with at most `C ℓ` cells, `ℓ = (log n)²`; a free name, or a cell, is used with probability at most `C ℓ / n`, and a cell
without imposed name with probability at most `C ℓ / n²`. -/
def HasPaths (Ck C : ℝ) : Prop :=
  ∀ (k : ℕ) (e f : Fin k → M.Cell) (s : Fin k → Fin 3), (k : ℝ) ≤ Ck * Real.log M.n → (∀ l, s l ≠ 2) →
    (∀ κ, Function.Injective (Sum.elim (fun l => M.na (e l) κ) fun l => M.na (f l) κ)) →
    ∑ l, (M.π (M.na (e l) (s l)) - M.π (M.na (f l) (s l))) = 0 →
    ∃ μ : Finset M.Cell × Finset M.Cell → ℝ, (∀ o, 0 ≤ μ o) ∧ ∑ o, μ o = 1 ∧
      (∀ o, μ o ≠ 0 → Realises M e f s o.1 o.2 ∧ ((o.1 ∪ o.2).card : ℝ) ≤ C * Real.log M.n ^ 2) ∧
      (∀ v, ¬Imposed M e f s v →
        ∑ o ∈ univ.filter (fun o => M.deg (o.1 ∪ o.2) v ≠ 0), μ o ≤ C * Real.log M.n ^ 2 / M.n) ∧
      (∀ c, ∑ o ∈ univ.filter (fun o => c ∈ o.1 ∪ o.2), μ o ≤ C * Real.log M.n ^ 2 / M.n) ∧
      ∀ c, (∀ κ, ¬Imposed M e f s (κ, M.na c κ)) →
        ∑ o ∈ univ.filter (fun o => c ∈ o.1 ∪ o.2), μ o ≤ C * Real.log M.n ^ 2 / (M.n : ℝ) ^ 2

end Paths

/-! ## Linear hypergraphs with four vertices in each edge -/

/-- Edges `f : F` with four different vertices; two different edges have at most one common vertex. -/
structure Hyp (V F : Type) where
  inc : F → Fin 4 → V
  inj : ∀ f, Function.Injective (inc f)
  lin : ∀ f f', f ≠ f' → ∀ i i' j j', inc f i = inc f' i' → inc f j = inc f' j' → i = j

namespace Hyp

variable {V F : Type} (X : Hyp V F)

def Matching (S : Finset F) : Prop := ∀ f ∈ S, ∀ f' ∈ S, f ≠ f' → ∀ i j, X.inc f i ≠ X.inc f' j

def Covers (S : Finset F) (u : V) : Prop := ∃ f ∈ S, ∃ i, X.inc f i = u

end Hyp

/-- The resources: the cells, and the pairs (index, name). -/
abbrev Res (M : Model) (ι : Type) := M.Cell ⊕ (ι × M.Nam)

/-- The four resources used when the cell `e` is assigned to the index `i`. -/
def res (M : Model) {ι : Type} (f : ι × M.Cell) : Fin 4 → Res M ι :=
  Fin.cons (.inl f.2) fun k => .inr (f.1, (k, M.na f.2 k))

end Groups
