module

public import Groups.Defs
public import Schedules.Interface

/-!
# The intermediate results, as named propositions

The sections are those of the article `group-transversals`. Constants and thresholds never depend on the group, on `E`, on the
sets `U i`, on the draw; the dependence on `K` and on the constants of the paths is visible in the order of the quantifiers.
`a` is symbolic; every step is for all small `a`. The arrows at the end say what each step may use.
-/

@[expose] public section

namespace Groups

open Finset

/-! ## Upper bound (section 2) -/

/-- The number of completions is at most `exp (n² (log n - 3 + O(n^(-1/4))))`. -/
def UpperCompletion : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∀ (M : Model) (ι : Type) [Fintype ι] [DecidableEq ι] (E : Finset M.Cell) (U : ι → Finset M.Nam),
    Setting M K E U → 0 < numCompletions M.L E U →
      Real.log (numCompletions M.L E U) ≤ (M.n : ℝ) ^ 2 * (Real.log M.n - 3) + C * (M.n : ℝ) ^ (2 - 1 / 4 : ℝ)

/-! ## The random sets (section 3) -/

/-- **Closing.** There are reserves of the right sizes such that every rest can be assigned. -/
def Closing : Prop :=
  ∀ a, Small a → ∀ K : ℕ, ∃ n₀ : ℕ, ∀ (M : Model) (ι : Type) [Fintype ι] [DecidableEq ι] (E : Finset M.Cell)
    (U : ι → Finset M.Nam), n₀ ≤ M.n → Setting M K E U → ∃ d : Draw M ι, d.Valid E U ∧ d.Sizes a ∧ d.Closing a E U

/-! ## Weights and greedy procedure (section 4) -/

/-- **Weights with margins `1 ± 11 ξ`** on the resources `S` which remain. -/
def Weights : Prop :=
  ∃ C : ℝ, ∀ (M : Model) (ι : Type) [Fintype ι] [DecidableEq ι] (ϑ ξ : ℝ) (S : Finset (Res M ι)), 0 < ξ → ξ ≤ ϑ → ϑ ≤ 1 / 50 →
    Fintype.card ι = M.n →
    (∀ u ∈ S, (1 - ϑ) * M.n ≤ ((univ.filter fun f : ι × M.Cell => (∃ k, res M f k = u) ∧ ∀ k, res M f k ∈ S).card : ℝ)) →
    (∀ v : M.Nam, |((univ.filter fun i : ι => (.inr (i, v) : Res M ι) ∈ S).card : ℝ) -
      (univ.filter fun e : M.Cell => M.na e v.1 = v.2 ∧ (.inl e : Res M ι) ∈ S).card| ≤ ξ * M.n) →
    (∀ i k k', |((univ.filter fun x : M.α => (.inr (i, (k, x)) : Res M ι) ∈ S).card : ℝ) -
      (univ.filter fun x : M.α => (.inr (i, (k', x)) : Res M ι) ∈ S).card| ≤ ξ * M.n) →
    ∃ w : ι × M.Cell → ℝ, (∀ f, 0 ≤ w f) ∧ (∀ f, (¬∀ k, res M f k ∈ S) → w f = 0) ∧
      (∀ f, (∀ k, res M f k ∈ S) → |M.n * w f - 1| ≤ C * ϑ) ∧
      ∀ u ∈ S, |∑ f ∈ univ.filter (fun f => ∃ k, res M f k = u), w f - 1| ≤ 11 * ξ

/-- **Freedman's inequality** for finite processes, with simple constants. -/
def Freedman : Prop :=
  ∀ (α : Type) [Fintype α] (K : Schedules.Kern α) (T : ℕ) (ζ : List α → α → ℝ) (B W x : ℝ), 0 < B → 0 < W → 0 ≤ x →
    (∀ h, h.length < T → K.mean (ζ h) h = 0) → (∀ h a, h.length < T → K.p h a ≠ 0 → |ζ h a| ≤ B) →
    (∀ h : List α, h.length = T → ∑ t ∈ range T, K.mean (fun a => ζ (h.take t) a ^ 2) (h.take t) ≤ W) →
      K.pr T (fun h => x ≤ |Schedules.pathSum ζ h|) ≤ 2 * Real.exp (-min (x ^ 2 / (4 * W)) (x / (2 * B)))

/-- **The greedy procedure**: many almost perfect matchings of a linear hypergraph with almost equal margins, which leave a small
part of each test set uncovered. -/
def Greedy : Prop :=
  ∀ a, Small a → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V F τ : Type) [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    [Fintype τ] (X : Hyp V F) (w : F → ℝ) (θ : ℝ) (S : τ → Finset V) (m : τ → ℝ), bb a n ≤ θ → θ * Real.log n ≤ 1 →
    4 * (n : ℝ) ^ 2 * (1 - θ) ≤ Fintype.card V → (Fintype.card V : ℝ) ≤ 4 * (n : ℝ) ^ 2 →
    (∀ f, 0 ≤ w f ∧ w f ≤ (1 + θ) / n) →
    (∀ u, |∑ f ∈ univ.filter (fun f => ∃ i, X.inc f i = u), w f - 1| ≤ (n : ℝ) ^ (-(1 / 4) : ℝ)) →
    (Fintype.card τ : ℝ) ≤ (n : ℝ) ^ 3 →
    (∀ s, ((S s).card : ℝ) ≤ m s ∧ (n : ℝ) ^ (7 / 10 : ℝ) ≤ m s ∧ m s ≤ 4 * (n : ℝ) ^ 2) →
      ∃ 𝓜 : Finset (Finset F),
        Real.exp ((n : ℝ) ^ 2 * (Real.log n - 3) - C * θ * (n : ℝ) ^ 2 * Real.log n) ≤ 𝓜.card ∧
        ∀ Q ∈ 𝓜, X.Matching Q ∧ (n : ℝ) ^ 2 * (1 - C * θ) ≤ Q.card ∧ (∀ f ∈ Q, w f ≠ 0) ∧
          ∀ s, ∀ N ⊆ S s, (∀ u ∈ N, ¬X.Covers Q u) → (N.card : ℝ) ≤ bb a n * m s / 2

/-! ## Lists of rectangles (section 5) -/

/-- **Networks**: a fixed sparse graph through which every vector with entries `-1, 0, 1` and sum zero can be routed. A vertex
sends and receives at most one unit; a terminal with the value `0` is not used. -/
def Networks : Prop :=
  ∃ C : ℝ, ∀ (T : Type) [Fintype T] [DecidableEq T], ∃ (F : Type) (_ : Fintype F) (_ : DecidableEq F)
    (A : Finset ((T ⊕ F) × (T ⊕ F))), (∀ e ∈ A, e.1 ≠ e.2) ∧
    (Fintype.card F : ℝ) ≤ C * (Fintype.card T * Real.log (2 * Fintype.card T)) ∧
    (∀ v, ((A.filter fun e => e.1 = v ∨ e.2 = v).card : ℝ) ≤ C) ∧
    ∀ f : T → ℤ, (∀ t, f t = -1 ∨ f t = 0 ∨ f t = 1) → ∑ t, f t = 0 → ∃ S ⊆ A,
      (∀ t, (S.filter fun e => e.1 = .inl t).card = (if f t = 1 then 1 else 0) ∧
        (S.filter fun e => e.2 = .inl t).card = if f t = -1 then 1 else 0) ∧
      ∀ v : F, (S.filter fun e => e.1 = .inr v).card = (S.filter fun e => e.2 = .inr v).card ∧
        (S.filter fun e => e.1 = .inr v).card ≤ 1

/-- **Dense tables**, with formal rows `F` and formal columns `Y`; `Ap`, `Am`: the allowed positive and negative uses. -/
def DenseLists : Prop :=
  ∃ C : ℝ, ∀ (J X : Type) [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X] (Ap Am : J × X → Prop),
    ∃ (F Y : Type) (_ : Fintype F) (_ : Fintype Y) (_ : DecidableEq F) (_ : DecidableEq Y)
      (l : Finset (Rect (J ⊕ F) (X ⊕ Y))), (∀ r ∈ l, r.Ok) ∧
      (∀ D : J × X → ℤ, (∀ p, D p = 0 ∨ (D p = 1 ∧ Ap p) ∨ (D p = -1 ∧ Am p)) → ZeroMargins D → Gen l (ext D)) ∧
      (∀ r ∈ l, ∀ i x, (r.Pos (.inl i, .inl x) → Ap (i, x)) ∧ (r.Neg (.inl i, .inl x) → Am (i, x))) ∧
      (∀ p, (uses l p : ℝ) ≤ C) ∧
      (∀ i, (rowUses l (.inl i) : ℝ) ≤ C * (Fintype.card X * Real.log (2 * Fintype.card X))) ∧
      (∀ i, (rowUses l (.inr i) : ℝ) ≤ C) ∧
      (∀ x, (colUses l x : ℝ) ≤ C * (Fintype.card J * Real.log (2 * Fintype.card J))) ∧
      (l.card : ℝ) ≤ C * (Fintype.card J * Fintype.card X * Real.log (2 * Fintype.card J) * Real.log (2 * Fintype.card X))

/-- `L = n^(1 - α/3) (log n)²`. -/
noncomputable def Lr (α : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (1 - α / 3) * Real.log n ^ 2

/-- A table of signs with at most `m` places in each row and each column. -/
structure Signs {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X] (sg : J × X → ℤ) (m : ℝ) : Prop where
  val : ∀ p, sg p = -1 ∨ sg p = 0 ∨ sg p = 1
  row : ∀ i, ((univ.filter fun x => sg (i, x) ≠ 0).card : ℝ) ≤ m
  col : ∀ x, ((univ.filter fun i => sg (i, x) ≠ 0).card : ℝ) ≤ m

/-- A set of forbidden places outside the support, with at most `m` places in each row and each column. -/
structure Forbidden {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X] (sg : J × X → ℤ)
    (Φ : Finset (J × X)) (m : ℝ) : Prop where
  out : ∀ p ∈ Φ, sg p = 0
  row : ∀ i, ((univ.filter fun x => (i, x) ∈ Φ).card : ℝ) ≤ m
  col : ∀ x, ((univ.filter fun i => (i, x) ∈ Φ).card : ℝ) ≤ m

/-- **Sparse tables**, with formal rows and columns. -/
def SparseLists : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (J X : Type) [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
    (sg : J × X → ℤ), n₀ ≤ Fintype.card J → Fintype.card X ≤ Fintype.card J →
    (Fintype.card J : ℝ) ≤ Fintype.card X * Real.log (Fintype.card J) ^ 2 →
    Signs sg ((Fintype.card J : ℝ) ^ (1 - α)) →
    ∃ (F Y : Type) (_ : Fintype F) (_ : Fintype Y) (_ : DecidableEq F) (_ : DecidableEq Y)
      (l : Finset (Rect (J ⊕ F) (X ⊕ Y))), (∀ r ∈ l, r.Ok) ∧
      (∀ D, Carried sg D → ZeroMargins D → Gen l (ext D)) ∧
      (∀ r ∈ l, ∀ i x, (r.Pos (.inl i, .inl x) → sg (i, x) = 1) ∧ (r.Neg (.inl i, .inl x) → sg (i, x) = -1)) ∧
      (∀ p, (uses l p : ℝ) ≤ C) ∧ (∀ i, (rowUses l i : ℝ) ≤ C * Lr α (Fintype.card J)) ∧
      (∀ x, (colUses l x : ℝ) ≤ C * Lr α (Fintype.card J)) ∧
      (l.card : ℝ) ≤ C * ((Fintype.card J : ℝ) ^ (2 - 2 * α / 3) * Real.log (Fintype.card J) ^ 2)

/-- **Lists of rectangles**, without formal names. (c): for a place, a sign and another row, at most one rectangle. -/
def RectLists : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (J X : Type) [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
    (sg : J × X → ℤ) (Φ : Finset (J × X)), n₀ ≤ Fintype.card J → Fintype.card X ≤ Fintype.card J →
    (Fintype.card J : ℝ) ≤ Fintype.card X * Real.log (Fintype.card J) ^ 2 →
    Signs sg ((Fintype.card J : ℝ) ^ (1 - α)) → Forbidden sg Φ ((Fintype.card J : ℝ) ^ (1 - α)) →
    ∃ l : Finset (Rect J X), (∀ r ∈ l, r.Ok) ∧
      (∀ D, Carried sg D → ZeroMargins D → Gen l D) ∧
      (∀ r ∈ l, ∀ p, (r.Pos p → sg p ≠ -1 ∧ p ∉ Φ) ∧ (r.Neg p → sg p ≠ 1 ∧ p ∉ Φ)) ∧
      (∀ p, (uses l p : ℝ) ≤ C) ∧
      (∀ p j, (l.filter fun r => r.Pos p ∧ r.Rows p.1 j).card ≤ 1 ∧ (l.filter fun r => r.Neg p ∧ r.Rows p.1 j).card ≤ 1) ∧
      (∀ i, ((univ.filter fun x => 0 < uses l (i, x)).card : ℝ) ≤ C * Lr α (Fintype.card J)) ∧
      ∀ x, ((univ.filter fun i => 0 < uses l (i, x)).card : ℝ) ≤ C * Lr α (Fintype.card J)

/-! ## Labels (section 6) -/

/-- **The alphabet**: `O(log |H|)` digits with values `val s ≠ 0`; every element is a sum of different digits `dig h`; the relations
`rel r` form a basis of the relations between the digits, the coefficients `co v r` being small and additive. -/
def Alphabet : Prop :=
  ∃ C : ℝ, ∀ (H : Type) [AddCommGroup H] [Fintype H], ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (val : S → H)
    (dig : H → Finset S) (rel : S → S → ℤ) (co : (S → ℤ) → S → ℤ),
    (Fintype.card S : ℝ) ≤ C * Real.log (Fintype.card H) ∧ (∀ s, val s ≠ 0) ∧ (∀ h, ∑ s ∈ dig h, val s = h) ∧
    (∀ r, ∑ s, rel r s • val s = 0) ∧ (∀ r, ((∑ s, |rel r s| : ℤ) : ℝ) ≤ C * Real.log (Fintype.card H)) ∧
    (∀ v : S → ℤ, ∑ s, v s • val s = 0 → (∀ s, ∑ r, co v r * rel r s = v s) ∧
      ∀ B : ℤ, (∀ s, |v s| ≤ B) → ∀ r, |co v r| ≤ 5 * B) ∧
    ∀ v v' : S → ℤ, ∑ s, v s • val s = 0 → ∑ s, v' s • val s = 0 → co (v + v') = co v + co v'

/-- **Carries**: a fixed family of arcs between indices, from which every vector with entries at most `B` and sum zero is a
partial sum; few arcs at each index. -/
def CarryLists : Prop :=
  ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ), ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (s t : A → ι),
    (∀ e, s e ≠ t e) ∧
    (∀ i, ((univ.filter fun e => s e = i ∨ t e = i).card : ℝ) ≤ C * ((B + 1) * Real.log (2 * Fintype.card ι * (B + 1)))) ∧
    ∀ c : ι → ℤ, (∀ i, |c i| ≤ B) → ∑ i, c i = 0 →
      ∃ Q : Finset A, ∀ i, ∑ e ∈ Q, ((if i = s e then 1 else 0) - if i = t e then 1 else 0) = c i

/-- **Lists of balanced operations** (the main result of section 6). -/
def Labels : Prop :=
  ∀ a, Small a → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (M : Model) (ι : Type) [Fintype ι] [DecidableEq ι] (sg : ι × M.Nam → ℤ)
    (Φ : Finset (ι × M.Nam)), n₀ ≤ M.n → Fintype.card ι = M.n → (∀ i x, sg (i, (2, x)) = 0) →
    Signs sg ((M.n : ℝ) ^ (1 - 99 / 100 * a)) → Forbidden sg Φ ((M.n : ℝ) ^ (1 - 99 / 100 * a)) →
    ∃ l : Finset (Op M ι), (∀ o ∈ l, o.Ok (C * Real.log M.n)) ∧
      (∀ D, Defect sg D → OpGen l D) ∧
      (∀ o ∈ l, ∀ p, (o.Pos p → sg p ≠ -1 ∧ p ∉ Φ) ∧ (o.Neg p → sg p ≠ 1 ∧ p ∉ Φ)) ∧
      (∀ p, ((l.filter fun o => o.Pos p ∨ o.Neg p).card : ℝ) ≤ C) ∧
      (∀ p j, (l.filter fun o => o.Pos p ∧ o.Rows p.1 j).card ≤ 1) ∧
      (∀ i, ((univ.filter fun v => ∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v)).card : ℝ) ≤ qq a M.n * M.n) ∧
      ∀ v, ((univ.filter fun i => ∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v)).card : ℝ) ≤ qq a M.n * M.n

/-! ## Installation (section 8) -/

/-- The sets `P i` prepared for the corrections: degree `2` on `T i`, `0` on the reserved and on the absent names, at most `1`
elsewhere; every table of defects can be removed by redistributing their cells. -/
structure Installed (M : Model) {ι : Type} [Fintype ι] [DecidableEq ι] (a C : ℝ) (E : Finset M.Cell) (U : ι → Finset M.Nam)
    (d : Draw M ι) (P : ι → Finset M.Cell) : Prop where
  cells : ∀ i, P i ⊆ E \ d.E₀
  disj : ∀ i j, i ≠ j → Disjoint (P i) (P j)
  zero : ∀ i v, v ∈ U i ∨ v ∈ d.R i → M.deg (P i) v = 0
  two : ∀ i, ∀ v ∈ d.T i, M.deg (P i) v = 2
  one : ∀ i v, v ∉ d.T i → M.deg (P i) v ≤ 1
  size_class : ∀ i, ((P i).card : ℝ) ≤ C * Real.sqrt (qq a M.n) * M.n
  size_name : ∀ v, ((∑ i, M.deg (P i) v : ℕ) : ℝ) ≤ C * Real.sqrt (qq a M.n) * M.n
  swap : ∀ D, Defect d.sg D → ∃ P' : ι → Finset M.Cell, (∀ i j, i ≠ j → Disjoint (P' i) (P' j)) ∧
    univ.biUnion P' = univ.biUnion P ∧ ∀ i v, (M.deg (P' i) v : ℤ) = M.deg (P i) v - D (i, v)

/-- **Installation of the corrections.** `Ck` depends on `a` only; the group occurs only through `HasPaths`. -/
def Installation : Prop :=
  ∀ a, Small a → ∃ Ck : ℝ, ∀ (Cp : ℝ) (K : ℕ), ∃ C : ℝ, ∃ n₀ : ℕ, ∀ M : Model, n₀ ≤ M.n → HasPaths M Ck Cp →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Finset M.Cell) (U : ι → Finset M.Nam) (d : Draw M ι), Setting M K E U →
      d.Valid E U → d.Sizes a → ∃ P, Installed M a C E U d P

/-! ## Lower bound (section 9) -/

/-- **The lower bound, for every class of models which has paths.** -/
def CoreLower : Prop :=
  ∃ c > (0 : ℝ), ∃ Ck : ℝ, ∀ (Cp : ℝ) (K : ℕ), ∃ C : ℝ, ∃ n₀ : ℕ, ∀ M : Model, n₀ ≤ M.n → HasPaths M Ck Cp →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Finset M.Cell) (U : ι → Finset M.Nam), Setting M K E U → Balanced M U →
      0 < numCompletions M.L E U ∧
        (M.n : ℝ) ^ 2 * (Real.log M.n - 3) - C * (M.n : ℝ) ^ (2 - c) ≤ Real.log (numCompletions M.L E U)

/-! ## Paths (sections 7 and 10) -/

/-- **Abelian groups**: explicit paths. -/
def PathsAbelian : Prop :=
  ∀ Ck : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G], n₀ ≤ Fintype.card G →
    HasPaths (abModel G) Ck C

/-! ## The arrows -/

def StepGreedy : Prop := Freedman → Greedy
def StepDense : Prop := Networks → DenseLists
def StepSparse : Prop := DenseLists → SparseLists
def StepRect : Prop := SparseLists → RectLists
def StepCarry : Prop := Networks → CarryLists
def StepLabels : Prop := RectLists → Alphabet → CarryLists → Labels
def StepInstall : Prop := Labels → Installation
def StepCore : Prop := Closing → Weights → Greedy → Installation → CoreLower
def StepCompletion : Prop := UpperCompletion → CoreLower → PathsAbelian → TheoremCompletionAbelian
def StepCount : Prop := TheoremCompletionAbelian → TheoremAbelian

end Groups
