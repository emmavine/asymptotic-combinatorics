module

public import Gray.FoldBounds
public import Gray.WalkContacts
public import Gray.CubeSpread

/-!
# Objects of the paper

Positions are the vertices of `Q d`, that is, the words `V d = Fin d → Bool`, and `bitFlip i v` flips the bit `i`.
A set of horizontal edges is a graph `X ≤ Q d` on `V d`. A field on the edges is a function `x v i`, the value on the edge
of direction `i` at `v`; it is symmetric if `x (bitFlip i v) i = x v i`.

Powers of `log d` are replaced by small powers of `d`: the bounds `O_*(d^a)` of the paper become `d^(a+η)`, for large `d`.
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine

abbrev Q (d : ℕ) : SimpleGraph (V d) := Gray3.Q d

variable {d : ℕ}

/-- Degree in a graph. -/
abbrev deg {α : Type} (G : SimpleGraph α) (x : α) : ℕ := (G.neighborSet x).ncard

/-- The vertices that are not isolated, `V(R)` in the paper. -/
def ends (R : SimpleGraph (V d)) : Finset (V d) := univ.filter fun v => ∃ w, R.Adj v w

/-- The neighbours of `v` in a set `S`. -/
def nbrs (S : Finset (V d)) (v : V d) : Finset (Fin d) := univ.filter fun i => bitFlip i v ∈ S

/-! ## Fields -/

abbrev Field (d : ℕ) := V d → Fin d → ℝ

def Symm (x : Field d) : Prop := ∀ v i, x (bitFlip i v) i = x v i

/-- Incident sums. -/
def bd (x : Field d) (v : V d) : ℝ := ∑ i, x v i

/-- Average over the `d` translations by one bit, `W` in the paper. -/
def av (x : Field d) : Field d := fun v i => (∑ j, x (bitFlip j v) i) / d

/-- The same average for functions of vertices. -/
def avV (f : V d → ℝ) (v : V d) : ℝ := (∑ j, f (bitFlip j v)) / d

/-- Twice the square norm: every edge is counted from its two ends. -/
def sq (x : Field d) : ℝ := ∑ v, ∑ i, x v i ^ 2

/-- `M(x) ≤ a`. -/
def IncLe (x : Field d) (a : ℝ) : Prop := ∀ v, ∑ i, |x v i| ≤ a

def ind (S : Finset (V d)) (v : V d) : ℝ := if v ∈ S then 1 else 0

/-- Indicator of a set of edges. -/
def indE (X : SimpleGraph (V d)) : Field d := fun v i => if X.Adj v (bitFlip i v) then 1 else 0

/-! ## Openings -/

/-- `T = V d^(-1.12)`. -/
def T (d : ℕ) : ℝ := 2 ^ d * (d : ℝ) ^ (-(28 / 25) : ℝ)

/-- `ν_e(R)`, for the edge `e` of direction `i` at `v`: number of `j` such that the translate of `e` by `j` is in `R`. -/
def nu (R : SimpleGraph (V d)) (v : V d) (i : Fin d) : ℕ :=
  (univ.filter fun j => R.Adj (bitFlip j v) (bitFlip j (bitFlip i v))).card

/-- `Φ(R)`. The factor `1/2` is there because every edge is counted from its two ends. -/
def Phi (R : SimpleGraph (V d)) : ℝ :=
  (∑ v, ∑ i, (nu R v i : ℝ) * Real.log (1 + nu R v i)) / (2 * d * Real.log d)

/-- Six inner vertices of the path (2.5), for the oriented edge from `v` in direction `i`. The paper uses five of them;
`bitFlip k (bitFlip i v)` is extra here, so `HasRoom` below is slightly stronger than the condition of the paper. -/
def six (v : V d) (i j k l : Fin d) : Finset (V d) :=
  {bitFlip j v, bitFlip k (bitFlip j v), bitFlip l (bitFlip k (bitFlip j v)),
   bitFlip l (bitFlip k (bitFlip i v)), bitFlip k (bitFlip i v), bitFlip l (bitFlip i v)}

/-- The triples of distinct directions, different from `i`. -/
def triples (i : Fin d) : Finset (Fin d × Fin d × Fin d) :=
  univ.filter fun t => t.1 ≠ i ∧ t.2.1 ≠ i ∧ t.2.2 ≠ i ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

def alpha : ℝ := 1 / 100000

/-- `S` has room. -/
def HasRoom (S : Finset (V d)) : Prop :=
  ∀ v i, alpha * d ^ 3 ≤ (((triples i).filter fun t => Disjoint (six v i t.1 t.2.1 t.2.2) S).card : ℝ)

/-- Admissible matchings: Definition 2.1. Here `|S| = 2|R|`. -/
structure Admissible (B : Finset (V d)) (R : SimpleGraph (V d)) : Prop where
  le : R ≤ Q d
  matching : ∀ v, deg R v ≤ 1
  room : HasRoom (ends R)
  disj : Disjoint (ends R) B
  card : ((ends R).card : ℝ) ≤ 5 / 2 * T d
  phi : Phi R ≤ T d

/-! ## Contacts -/

/-- The set `B` of the positions of all contacts: its size, and its trace on the neighbourhoods. -/
structure GoodB (B : Finset (V d)) : Prop where
  card : (B.card : ℝ) ≤ 2 ^ d * (d : ℝ) ^ (-(899 / 1000) : ℝ)
  nbr : ∀ v, ((nbrs B v).card : ℝ) ≤ (d : ℝ) ^ (101 / 1000 : ℝ)

/-- The holes `H` of one layer, with a symmetric field `P` whose incident sums are the indicator of `H`, as in (4.3). The
third condition is a pointwise bound after three averages. -/
structure GoodHoles (B H : Finset (V d)) : Prop where
  sub : H ⊆ B
  card : (H.card : ℝ) ≤ 2 ^ d * (d : ℝ) ^ (-(999 / 1000) : ℝ)
  field : ∃ P : Field d, Symm P ∧ (∀ v, bd P v = ind H v) ∧
    IncLe (av P) ((d : ℝ) ^ (-(899 / 1000) : ℝ)) ∧ ∀ v i, |av (av (av P)) v i| ≤ (d : ℝ) ^ (-(7 / 5) : ℝ)

/-- A partial pairing of a set of vertices; it does not follow the edges of the cube. -/
structure Pairing (H : Finset (V d)) (π : SimpleGraph (V d)) : Prop where
  matching : ∀ v, deg π v ≤ 1
  sub : ends π ⊆ H

/-! ## One layer -/

/-- Property (i) of Proposition 2.2. -/
structure LayerGraph (B H : Finset (V d)) (R X : SimpleGraph (V d)) : Prop where
  le : X ≤ Q d
  deg_eq : ∀ v, deg X v = if v ∈ H ∪ ends R then 1 else 2
  disj : ∀ u v, X.Adj u v → ¬ R.Adj u v
  notB : ∀ u v, X.Adj u v → ¬ (u ∈ B ∧ v ∈ B)

/-- A component in which every vertex has degree two, that is, a cycle. -/
def Closed {α : Type} (Y : SimpleGraph α) (c : Y.ConnectedComponent) : Prop := ∀ v ∈ c.supp, deg Y v = 2

/-- The number of cycles. -/
def numClosed {α : Type} (Y : SimpleGraph α) : ℕ := {c : Y.ConnectedComponent | Closed Y c}.ncard

/-- `R'` consists of exactly one edge of `X` in every cycle of `Y`. -/
structure Opens (Y X R' : SimpleGraph (V d)) : Prop where
  le : R' ≤ X
  closed : ∀ u v, R'.Adj u v → Closed Y (Y.connectedComponentMk u)
  one : ∀ c, Closed Y c → ∃! e, e ∈ R'.edgeSet ∧ ∀ v ∈ e, v ∈ c.supp

/-- Proposition 2.2 for given `d` and given constant `C`. The final layer is the case `B = H = ∅`. -/
def OneLayerAt (C : ℝ) (d : ℕ) : Prop :=
  ∀ B H : Finset (V d), GoodB B → GoodHoles B H →
  ∀ R : SimpleGraph (V d), Admissible B R →
  ∀ π : SimpleGraph (V d), Pairing H π →
  ∃ 𝒳 : Finset (SimpleGraph (V d)), 𝒳.Nonempty ∧
    (∀ X ∈ 𝒳, LayerGraph B H R X) ∧
    2 ^ d * (Real.log d - 1) - H.card / 2 * Real.log (d / 2) - C * (T d * Real.log d) ≤ Real.log 𝒳.card ∧
    ∀ X ∈ 𝒳, (numClosed (X ⊔ R ⊔ π) : ℝ) ≤ 5 / 4 * T d ∧
      ∃ R', Admissible B R' ∧ Opens (X ⊔ R ⊔ π) X R'

/-- **Proposition 2.2.** -/
def OneLayer : Prop := ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, OneLayerAt C d

/-! ## Counting tools -/

/-- `F_d`, normalized logarithm of the number of perfect matchings of the cube. -/
abbrev freeEnergy (d : ℕ) : ℝ := Gray3.DegreeModel.freeEnergy d

/-- `β_d`, the value of the `d`-regular tree. -/
def beta (d : ℕ) : ℝ := (((d : ℝ) - 1) * Real.log (d - 1) - (d - 2) * Real.log d) / 2

/-- **Proposition 3.1**, upper bound: `F_d ≤ β_d + O(log d / d^2)`. -/
def PerfectMatchingUpper : Prop :=
  ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, freeEnergy d ≤ beta d + C * Real.log d / d ^ 2

/-- Schrijver's theorem for the cube. -/
def PerfectMatchingLower : Prop := ∀ d ≥ 2, beta d ≤ freeEnergy d

/-- The subgraphs of `Q d` with degree zero on `U`, one on `W`, two elsewhere. -/
def holed (U W : Finset (V d)) : Finset (SimpleGraph (V d)) :=
  univ.filter fun X => X ≤ Q d ∧ ∀ v, deg X v = if v ∈ U then 0 else if v ∈ W then 1 else 2

/-- Number of edges of the cube inside a set. -/
abbrev inner (S : Finset (V d)) : ℕ := Gray3.WalkCost.edges (Q d) S

/-- **Lemma 3.3.** -/
def HoledUpper : Prop :=
  ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ U W : Finset (V d), Disjoint U W → (holed U W).Nonempty →
    Real.log (holed U W).card ≤
      2 ^ d * (Real.log d - 1) - U.card * Real.log d - W.card / 2 * Real.log (d / 2) +
      C * (2 ^ d * Real.log d / d ^ 2 + ((U.card + W.card) * Real.log d + inner (U ∪ W)) / d)

/-- Binary entropy `h(x)`. -/
def hh (x : ℝ) : ℝ := -(x * Real.log x) - (1 - x) * Real.log (1 - x)

/-- The bracket of (3.12), in logarithmic form. -/
def vertexTerm (D b : ℕ) : ℝ :=
  Real.log (D.choose b) + b * Real.log (b / D) + (D - b : ℕ) * Real.log (1 - b / D)

/-- **Lemma 3.4** (Gurvits's method at prescribed degrees), for the subgraphs of a finite bipartite graph. -/
def Capacity : Prop :=
  ∀ (α : Type) [Fintype α] (G : SimpleGraph α) (c : α → Bool), (∀ u v, G.Adj u v → c u ≠ c v) →
  ∀ y : α → α → ℝ, (∀ u v, y u v = y v u) → (∀ u v, 0 ≤ y u v ∧ y u v ≤ 1) →
    (∀ u v, ¬ G.Adj u v → y u v = 0) →
  ∀ b : α → ℕ, (∀ u, ∑ v, y u v = b u) →
    (univ.filter fun X : SimpleGraph α => X ≤ G ∧ ∀ v, deg X v = b v).Nonempty ∧
    (∑ u, ∑ v, hh (y u v)) / 2 + ∑ v, vertexTerm (deg G v) (b v) ≤
      Real.log (univ.filter fun X : SimpleGraph α => X ≤ G ∧ ∀ v, deg X v = b v).card

/-! ## The contacts, Section 4 -/

/-- Union of the contact sets, and union over the pairs of layers of one layer. -/
def allB {m : ℕ} (c : Fin m → Finset (V d)) : Finset (V d) := univ.biUnion c
def holesOf {m : ℕ} (I : Finset (Fin m)) (c : Fin m → Finset (V d)) : Finset (V d) := I.biUnion c

/-- **Lemma 4.1.** There are `m` pairs of layers, indexed by `Fin m`; the layer `a` meets the pairs in `I a`. Each pair
receives `q` contacts, with `q` close to `2V/d`. -/
def Contacts : Prop :=
  ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ m N : ℕ, ∀ I : Fin N → Finset (Fin m),
    (m : ℝ) ≤ (d : ℝ) ^ (1 / 10 : ℝ) * Real.log d ^ 5 → N ≤ d → (∀ a, ((I a).card : ℝ) ≤ Real.log d ^ 2) →
    ∃ q : ℕ, (q : ℝ) ≤ 2 * 2 ^ d / d ∧
      2 * 2 ^ d / d * (1 - C * (d : ℝ) ^ (-(1 / 10) : ℝ) / Real.log d ^ 2) ≤ q ∧
    ∃ 𝒞 : Finset (Fin m → Finset (V d)), 𝒞.Nonempty ∧
      (∀ c ∈ 𝒞, (∀ i, (c i).card = q) ∧ (∀ i j, i ≠ j → Disjoint (c i) (c j)) ∧
        GoodB (allB c) ∧ ∀ a, GoodHoles (allB c) (holesOf (I a) c)) ∧
      m * q * (Real.log (d / 2) + 1 - C * (d : ℝ) ^ (-(1 / 10) : ℝ) / Real.log d ^ 2) ≤ Real.log 𝒞.card

/-! ## The edges at `B`, Section 5 -/

/-- `P` is a choice of the horizontal edges at `B`. -/
structure Saturates (B H S : Finset (V d)) (P : SimpleGraph (V d)) : Prop where
  le : P ≤ Q d
  one : ∀ u v, P.Adj u v → (u ∈ B ↔ v ∉ B)
  degB : ∀ v ∈ B, deg P v = if v ∈ H then 1 else 2
  deg_le : ∀ v ∉ B, deg P v ≤ 1
  degS : ∀ v ∈ S, deg P v = 0

/-- The set `A` of the other ends. -/
def other (B : Finset (V d)) (P : SimpleGraph (V d)) : Finset (V d) := ends P \ B

/-- (5.2): a bound for the neighbourhoods of `A`, and a pointwise bound after three averages. -/
structure GoodP (B : Finset (V d)) (P : SimpleGraph (V d)) : Prop where
  nbr : ∀ v, ((nbrs (other B P) v).card : ℝ) ≤ (d : ℝ) ^ (203 / 1000 : ℝ)
  cube : ∀ v i, |av (av (av (indE P))) v i| ≤ (d : ℝ) ^ (-(3 / 2) : ℝ)

/-- **Lemma 5.1.** -/
def Saturation : Prop :=
  ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ B H S : Finset (V d), GoodB B → GoodHoles B H → HasRoom S → Disjoint S B →
    ∃ 𝒜 : Finset (SimpleGraph (V d)), 𝒜.Nonempty ∧ (∀ P ∈ 𝒜, Saturates B H S P ∧ GoodP B P) ∧
      (2 * B.card - H.card) * Real.log d - (B.card - H.card) * Real.log 2
        - 2 ^ d * (d : ℝ) ^ (-(179 / 100) : ℝ) - S.card * (d : ℝ) ^ (-(89 / 100) : ℝ) ≤ Real.log 𝒜.card

/-- Two vertices of `A` joined by a path through `B`, possibly with a pair of `π`: an extra edge on `A`. -/
def Extra (B : Finset (V d)) (P π : SimpleGraph (V d)) (x y : V d) : Prop :=
  x ≠ y ∧ x ∉ B ∧ y ∉ B ∧ ((∃ b ∈ B, P.Adj x b ∧ P.Adj y b) ∨ ∃ b b', π.Adj b b' ∧ P.Adj x b ∧ P.Adj y b')

/-- The forbidden edges `ℱ`: from the two ends of an extra edge on `A` to a common neighbour outside `B`. -/
def Forbidden (B : Finset (V d)) (P π : SimpleGraph (V d)) (u v : V d) : Prop :=
  ∃ x y z, Extra B P π x y ∧ z ∉ B ∧ (Q d).Adj x z ∧ (Q d).Adj y z ∧ (u = x ∧ v = z ∨ u = z ∧ v = x)

/-- The graph `G` of the allowed ordinary edges, (5.5). -/
def ordinary (B : Finset (V d)) (P π R : SimpleGraph (V d)) : SimpleGraph (V d) where
  Adj u v := (Q d).Adj u v ∧ u ∉ B ∧ v ∉ B ∧ ¬ R.Adj u v ∧ ¬ Forbidden B P π u v ∧ ¬ Forbidden B P π v u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, fun e => h.2.2.2.1 e.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The degrees (5.3) of the ordinary edges, extended by zero on `B`. -/
def ordDeg (B : Finset (V d)) (P R : SimpleGraph (V d)) (v : V d) : ℕ :=
  if v ∈ B then 0 else if v ∈ other B P ∪ ends R then 1 else 2

/-- `X₀` is a choice of the ordinary edges. -/
def IsOrdinary (B : Finset (V d)) (P π R X₀ : SimpleGraph (V d)) : Prop :=
  X₀ ≤ ordinary B P π R ∧ ∀ v, deg X₀ v = ordDeg B P R v

/-- **Lemma 5.2.** The openings can be chosen with room. -/
def Room : Prop :=
  ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ B H : Finset (V d), GoodB B → GoodHoles B H →
    ∀ R : SimpleGraph (V d), R ≤ Q d → (∀ v, deg R v ≤ 1) → Disjoint (ends R) B →
    ∀ π, Pairing H π → ∀ P, Saturates B H (ends R) P → GoodP B P →
    ∀ X₀, IsOrdinary B P π R X₀ →
    ∃ R', Opens (P ⊔ X₀ ⊔ R ⊔ π) X₀ R' ∧ HasRoom (ends R')

/-! ## Fractional completion, Section 6 -/

/-- `g_v`, the indicator of `A ∪ S`. -/
def gg (B : Finset (V d)) (P R : SimpleGraph (V d)) : V d → ℝ := ind (other B P ∪ ends R)

/-- **Proposition 6.1**, as a statement on fields that vanish outside `G`. -/
structure Flow (B : Finset (V d)) (P R G : SimpleGraph (V d)) (z w : Field d) : Prop where
  symz : Symm z
  symw : Symm w
  zero : ∀ v i, ¬ G.Adj v (bitFlip i v) → z v i = 0 ∧ w v i = 0
  sum : ∀ v ∉ B, ∑ i, (if G.Adj v (bitFlip i v) then
      (2 - gg B P R v - gg B P R (bitFlip i v)) / d + z v i + w v i else 0) = 2 - gg B P R v
  z_nonneg : ∀ v i, 0 ≤ z v i
  z_le : ∀ v i, z v i ≤ (nu R v i + ind (ends R) v + ind (ends R) (bitFlip i v)) / d
  nonneg : ∀ v i, G.Adj v (bitFlip i v) →
      0 ≤ (2 - gg B P R v - gg B P R (bitFlip i v)) / d + w v i
  le_one : ∀ v i, G.Adj v (bitFlip i v) →
      (2 - gg B P R v - gg B P R (bitFlip i v)) / d + z v i + w v i ≤ 1 - alpha / 2
  half : ∀ v i, G.Adj v (bitFlip i v) → w v i < 0 →
      1 / (2 * d) ≤ (2 - gg B P R v - gg B P R (bitFlip i v)) / d + w v i
  inc : IncLe w ((d : ℝ) ^ (-(78 / 100) : ℝ))
  sq_le : sq w ≤ 2 ^ d * (d : ℝ) ^ (-(217 / 100) : ℝ) + (ends R).card * (d : ℝ) ^ (-(3 / 2) : ℝ)

/-- **Proposition 6.1.** -/
def Completion : Prop :=
  ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ B H : Finset (V d), GoodB B → GoodHoles B H →
    ∀ R : SimpleGraph (V d), R ≤ Q d → (∀ v, deg R v ≤ 1) → HasRoom (ends R) → Disjoint (ends R) B →
    ∀ π, Pairing H π → ∀ P, Saturates B H (ends R) P → GoodP B P →
    ∃ z w, Flow B P R (ordinary B P π R) z w

/-! ## The number of choices in one layer, Section 7 -/

/-- **Proposition 7.1**, together with the conclusion of Lemma 5.2 for the graphs that are counted. -/
def LayerCount : Prop :=
  ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ B H : Finset (V d), GoodB B → GoodHoles B H →
    ∀ R : SimpleGraph (V d), R ≤ Q d → (∀ v, deg R v ≤ 1) → HasRoom (ends R) → Disjoint (ends R) B →
    ∀ π, Pairing H π →
    ∃ 𝒳 : Finset (SimpleGraph (V d)), 𝒳.Nonempty ∧ (∀ X ∈ 𝒳, LayerGraph B H R X) ∧
      2 ^ d * (Real.log d - 1) - (H.card + (ends R).card) / 2 * Real.log (d / 2) - Phi R * Real.log d
        - 2 ^ d * (d : ℝ) ^ (-(23 / 20) : ℝ) - C * (ends R).card ≤ Real.log 𝒳.card ∧
      ∀ X ∈ 𝒳, ∃ R', Opens (X ⊔ R ⊔ π) X R' ∧ HasRoom (ends R') ∧ Disjoint (ends R') B

/-! ## Few cycles close, Section 8 -/

/-- Section 8: in a family with many elements, at least half of the graphs have few cycles, and no choice of one edge in
each cycle is concentrated. The margins `0.038` of (8.6) and `0.181` of (8.11) are inside this statement. -/
def FewCycles : Prop :=
  ∀ C : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ B H : Finset (V d), GoodB B → GoodHoles B H →
    ∀ R : SimpleGraph (V d), Admissible B R → ∀ π, Pairing H π →
    ∀ 𝒳 : Finset (SimpleGraph (V d)), 𝒳.Nonempty → (∀ X ∈ 𝒳, LayerGraph B H R X) →
      2 ^ d * (Real.log d - 1) - (H.card + (ends R).card) / 2 * Real.log (d / 2) - T d * Real.log d
        - C * T d ≤ Real.log 𝒳.card →
      𝒳.card ≤ 2 * (𝒳.filter fun X => (numClosed (X ⊔ R ⊔ π) : ℝ) ≤ 5 / 4 * T d ∧
        ∀ R', Opens (X ⊔ R ⊔ π) X R' → Phi R' ≤ T d).card

/-! ## The end of the proof, Sections 9 and 10 -/

/-- What Proposition 2.2 gives for one layer, in the form used by the construction: at least `N` choices, for every
admissible incoming matching and every pairing of the holes. The predicate `Adm` stands for admissibility. -/
def LayerChoices (Adm : SimpleGraph (V d) → Prop) (B H : Finset (V d)) (N : ℕ) : Prop :=
  ∀ R, Adm R → ∀ π, Pairing H π → ∃ 𝒳 : Finset (SimpleGraph (V d)), N ≤ 𝒳.card ∧
    ∀ X ∈ 𝒳, LayerGraph B H R X ∧ ∃ R', Adm R' ∧ Opens (X ⊔ R ⊔ π) X R'

/-- **Section 10**, the construction and its decoding, without estimates. The `2^b - 4` ordinary layers are numbered along a
Hamilton path of `Q b`; the layer `a` meets the pairs of layers `I a`. The matchings `R_i` have at most `t` edges. -/
def Gluing : Prop :=
  ∀ b ≥ 3, ∃ m : ℕ, ∃ I : Fin (2 ^ b - 4) → Finset (Fin m),
    2 * m ≤ 2 ^ b * b ∧ 2 ^ b * b ≤ 2 * m + 8 * b ∧ (∀ a, (I a).card ≤ b) ∧ ∑ a, (I a).card = 2 * m ∧
    ∀ d ≥ 2, ∀ t M : ℕ, ∀ N : Fin (2 ^ b - 4) → ℕ, ∀ 𝒞 : Finset (Fin m → Finset (V d)),
      (∀ c ∈ 𝒞, (∀ i j, i ≠ j → Disjoint (c i) (c j)) ∧ ∃ Adm : SimpleGraph (V d) → Prop, Adm ⊥ ∧
        (∀ R, Adm R → R ≤ Q d ∧ (∀ v, deg R v ≤ 1) ∧ Disjoint (ends R) (allB c) ∧ R.edgeSet.ncard ≤ t ∧
          (R ≠ ⊥ → ∀ a, M ≤ (GrayFold.Ports.required (Q d) R a).ncard)) ∧
        ∀ a, LayerChoices Adm (allB c) (holesOf (I a) c) (N a)) →
      𝒞.card * (∏ a, N a) * M ≤
        (∑ j ∈ range (t + 1), (d * 2 ^ d).choose j) ^ (2 ^ b - 4) * Gray3.H (d + b)

/-- The lower half of the theorem. -/
def LowerBound : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    Real.log n - 1 - C * (n : ℝ) ^ (-(11 / 10) : ℝ) ≤ Real.log (Gray3.H n : ℝ) / 2 ^ n

/-- The upper half of the theorem. -/
def UpperBound : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, Real.log (Gray3.H n : ℝ) / 2 ^ n ≤ Real.log n - 1 + C * Real.log n / n ^ 2

end GrayFine
