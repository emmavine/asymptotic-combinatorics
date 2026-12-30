module

public import Decomp.Mask.Family

@[expose] public section

/-!
# Simultaneous placement of the levels and of the copies (Proposition 11.2 of the article, polynomial degree): statements

The parts of the host are the fibres of `pt : V → σ`: one fibre if we work on all the
vertices, two fibres for a bipartite host. The rows of the basic sector are the vertices of the part `i₀`, the columns those of `j₀`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset ArcMarginals Realization Realization.Slicing Decomp.Sector Decomp.Mask

noncomputable section

variable {V σ B : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B]

/-- The basic sector: the block `I × J` of the walk. -/
def blk (G : SimpleGraph V) (d : ℕ) (I J : Finset V) (x : I) (y : J) : ℝ := walkMatrix G d x y

/-- **The host at the scale `n`.** -/
structure Frame (a β D F : ℝ) (nn : ℕ → ℕ) (n : ℕ) (G : SimpleGraph V) (d M : ℕ) (pt : V → σ) (i₀ j₀ : σ) (I J : Finset V) : Prop where
  regular : IsRegular G d
  deg_pos : 0 < d
  deg_le : (d : ℝ) ≤ (n : ℝ) ^ F
  size_pos : 0 < M
  part : ∀ s, #(univ.filter fun x => pt x = s) = M
  mem_I : ∀ x, x ∈ I ↔ pt x = i₀
  mem_J : ∀ x, x ∈ J ↔ pt x = j₀
  cover : ∀ x, x ∈ I ∨ x ∈ J
  adj : ∀ x y, G.Adj x y → x ∈ I → y ∈ J
  adj' : ∀ x y, G.Adj x y → x ∈ J → y ∈ I
  sector : IsSector a β D F nn n (blk G d I J)

/-- **The law of the copies** of a connected pattern `B` with the arcs `Arc`; the place `p` goes to the part `sB p`. -/
structure CopyLaw (a C₁ : ℝ) (n : ℕ) (G : SimpleGraph V) (d M : ℕ) (pt : V → σ) (i₀ j₀ : σ) (I J : Finset V) (Arc : B → B → Prop) (sB : B → σ)
    (ν : (B → V) → ℝ) : Prop where
  nonneg : ∀ φ, 0 ≤ ν φ
  sum_one : ∑ φ, ν φ = 1
  injective : ∀ φ, ν φ ≠ 0 → Function.Injective φ
  edge : ∀ φ, ν φ ≠ 0 → ∀ p q, Arc p q → G.Adj (φ p) (φ q)
  side : ∀ φ, ν φ ≠ 0 → ∀ p, pt (φ p) = sB p
  connected : ∀ p q, Relation.EqvGen Arc p q
  partner : ∀ p q, p ≠ q → ∀ x y, prob ν (fun φ => φ p = x ∧ φ q = y) ≤ (n : ℝ) ^ (-a) * prob ν fun φ => φ p = x
  arcs : ∀ p q, Arc p q → ∀ x y, prob ν (fun φ => φ p = x ∧ φ q = y) ≤ C₁ / (M * d)
  rows : ∀ p, sB p = i₀ → TransportRows (walkMatrix G d) I J ((n : ℝ) ^ (-a)) fun x => M * prob ν (fun φ => φ p = x) - 1
  cols : ∀ p, sB p = j₀ → TransportRows (fun y x => walkMatrix G d x y) J I ((n : ℝ) ^ (-a)) fun y => M * prob ν (fun φ => φ p = y) - 1

/-- **What has to be placed**: cells with a quota and a side; types of copies with a quota; the cell of each role. -/
structure Plan (σ B : Type) where
  Cell : Type
  Ty : Type
  [fC : Fintype Cell]
  [dC : DecidableEq Cell]
  [fT : Fintype Ty]
  [dT : DecidableEq Ty]
  q : Cell → ℕ
  side : Cell → σ
  qT : Ty → ℕ
  role : Ty → B → Cell

attribute [instance] Plan.fC Plan.dC Plan.fT Plan.dT

/-- The conditions on the quotas: the parts are filled, no quota is very small, the copies use a small part of the vertices. -/
structure Plan.Good (R : Plan σ B) (c₀ c₁ : ℝ) (n M : ℕ) (sB : B → σ) : Prop where
  inj : ∀ t p t' p', R.role t p = R.role t' p' → t = t' ∧ p = p'
  quota : ∀ t p, R.q (R.role t p) = R.qT t
  side_role : ∀ t p, R.side (R.role t p) = sB p
  total : ∀ s, ∑ c ∈ univ.filter (fun c => R.side c = s), R.q c = M
  low : ∀ c, (n : ℝ) ^ (-c₁) * M ≤ R.q c
  cells : (Fintype.card R.Cell : ℝ) ≤ (n : ℝ) ^ c₁
  types : (Fintype.card R.Ty : ℝ) ≤ (n : ℝ) ^ c₁
  load : ∑ t, (R.qT t : ℝ) ≤ (n : ℝ) ^ (-c₀) * M

/-- **A restriction**: cells for the rows, cells for the columns, a nominal density `p₀`. The error `n ^ (-A)` is used for the short levels. -/
structure Demand (R : Plan σ B) (a A : ℝ) (n M : ℕ) (i₀ j₀ : σ) (U U' : Finset R.Cell) (p₀ pₛ : ℝ) : Prop where
  rows : ∀ c ∈ U, R.side c = i₀
  cols : ∀ c ∈ U', R.side c = j₀
  low : (n : ℝ) ^ (-a / 1000) ≤ pₛ
  le : pₛ ≤ p₀
  le_one : p₀ ≤ 1
  rsum : |∑ c ∈ U, (R.q c : ℝ) - p₀ * M| ≤ (n : ℝ) ^ (-A) * M
  csum : |∑ c ∈ U', (R.q c : ℝ) - p₀ * M| ≤ (n : ℝ) ^ (-A) * M

open Classical in
/-- The active places of a restriction. -/
def active {C : Type} [DecidableEq C] (I J : Finset V) (cell : V → C) (U U' : Finset C) : Finset (I ⊕ J) :=
  univ.filter fun z => Sum.elim (fun x : I => cell x ∈ U) (fun y : J => cell y ∈ U') z

/-- **A set of arcs of the copies**: triples (type, place on a row, place on a column), joined by an arc of the pattern in one of the directions. -/
structure ArcSet (R : Plan σ B) (Arc : B → B → Prop) (sB : B → σ) (i₀ j₀ : σ) (A : Finset (R.Ty × B × B)) : Prop where
  row : ∀ z ∈ A, sB z.2.1 = i₀
  col : ∀ z ∈ A, sB z.2.2 = j₀
  arc : ∀ z ∈ A, Arc z.2.1 z.2.2 ∨ Arc z.2.2 z.2.1

open Classical in
/-- The `0-1` matrix of the edges of the copies for the triples in `A`. -/
def copyEdges {R : Plan σ B} (I J : Finset V) (copies : R.Ty → Finset (B → V)) (A : Finset (R.Ty × B × B)) (x : I) (y : J) : ℝ :=
  if ∃ z ∈ A, ∃ φ ∈ copies z.1, φ z.2.1 = x ∧ φ z.2.2 = y then 1 else 0

/-- **A placement**: the cells have exactly their quotas, and the cells of the roles are filled by disjoint copies. -/
structure Placed (R : Plan σ B) (pt : V → σ) (ν : (B → V) → ℝ) (cell : V → R.Cell) (copies : R.Ty → Finset (B → V)) : Prop where
  side : ∀ x, R.side (cell x) = pt x
  count : ∀ c, #(univ.filter fun x => cell x = c) = R.q c
  card : ∀ t, #(copies t) = R.qT t
  supp : ∀ t, ∀ φ ∈ copies t, ν φ ≠ 0
  cell_copy : ∀ t, ∀ φ ∈ copies t, ∀ p, cell (φ p) = R.role t p
  covered : ∀ x t p, cell x = R.role t p → ∃ φ ∈ copies t, φ p = x
  disjoint : ∀ t t', ∀ φ ∈ copies t, ∀ φ' ∈ copies t', ∀ p p', φ p = φ' p' → t = t' ∧ φ = φ'

/-- **Simultaneous placement.** The threshold depends only on the pattern, the exponents and the function `nn`. -/
def PlacementTheorem : Prop :=
  ∀ (σ B : Type) [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B] [Nonempty B] (Arc : B → B → Prop) (sB : B → σ) (i₀ j₀ : σ)
    (a β D F A c₀ c₁ C₁ : ℝ), 0 < a → a ≤ 1 / 4 → 0 ≤ β → 0 < D → 0 ≤ F → β + D + 2 * a < A → 0 < c₀ → 0 ≤ c₁ → 0 ≤ C₁ →
    ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d M : ℕ) (pt : V → σ) (I J : Finset V)
      (ν : (B → V) → ℝ) (R : Plan σ B), Frame a β D F nn n G d M pt i₀ j₀ I J → CopyLaw a C₁ n G d M pt i₀ j₀ I J Arc sB ν →
      R.Good c₀ c₁ n M sB → ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (U U' : κ → Finset R.Cell) (p₀ pₛ : κ → ℝ), (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ c₁ →
      (∀ k, Demand R a A n M i₀ j₀ (U k) (U' k) (p₀ k) (pₛ k)) → ∀ (η : Type) [Fintype η] (𝒜 : η → Finset (R.Ty × B × B)) (θ : ℝ),
      (Fintype.card η : ℝ) ≤ (n : ℝ) ^ c₁ → (∀ e, ArcSet R Arc sB i₀ j₀ (𝒜 e)) → (n : ℝ) ^ (-a / 8) ≤ θ → θ ≤ 1 →
      ∃ (cell : V → R.Cell) (copies : R.Ty → Finset (B → V)), Placed R pt ν cell copies ∧
        (∀ k S, Mask.Near (blk G d I J) (radius a β D) ((n : ℝ) ^ (a / 10) / 2) S (active I J cell (U k) (U' k)) →
          Restricted a β D F nn n (blk G d I J) (p₀ k) (pₛ k) S) ∧
        ∀ e, ∀ g ∈ slowSpace (placeWalk (blk G d I J)) θ,
          En (copyEdges I J copies (𝒜 e)) g ≤ (C₁ * (∑ z ∈ 𝒜 e, (R.qT z.1 : ℝ)) / M + (n : ℝ) ^ (-1 : ℝ)) * En (blk G d I J) g

end

end Decomp.Place
