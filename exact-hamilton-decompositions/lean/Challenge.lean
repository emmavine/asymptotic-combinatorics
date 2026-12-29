module

public import Mathlib

/-!
# Exact Hamilton decompositions of odd graphs, middle levels graphs and generalized Johnson graphs: the statements to read

This file imports only Mathlib. Each `sorry` is intentional: these are the statements to be proved. They are proved under the same names, with the same
definitions, in the folder `Decomp/`, imported by `Solution.lean`. The numbers of theorems are those of the article.

1. Exact Hamilton decompositions and their number; comparison with the partitions of the set of edges, in the words of Mathlib (Definition 1.1).
2. The graphs.
3. Odd graphs and middle levels graphs: existence and number (Theorem 1.2).
4. Generalized Johnson graphs and their bipartite double covers: existence and number, for all degrees (Theorem 1.3).
5. The criterion, only when the degree is at most a fixed power of `log N` (a part of Theorem 4.3).

All the thresholds are only shown to exist. The random ordered decompositions of the article are not formalized.
-/

@[expose] public section

/-! ## 1. Exact Hamilton decompositions -/

namespace Decomp

variable {V : Type}

/-- Every vertex of `G` has exactly `d` neighbours. -/
def IsRegular (G : SimpleGraph V) (d : ℕ) : Prop := ∀ v, (G.neighborSet v).ncard = d

/-- A Hamilton cycle, given by its graph on all the vertices: connected, with exactly two neighbours at each vertex. -/
structure IsHamiltonCycle (C : SimpleGraph V) : Prop where
  connected : C.Connected
  two_neighbours : IsRegular C 2

/-- A perfect matching, given by its graph on all the vertices: exactly one neighbour at each vertex. -/
def IsPerfectMatching (M : SimpleGraph V) : Prop := IsRegular M 1

/-- The edges of `G` are partitioned into the `⌊d / 2⌋` Hamilton cycles `C i` and the matching `M`, which is perfect for
odd `d` and empty for even `d`. -/
structure IsExactDecomposition (G : SimpleGraph V) (d : ℕ) (C : Fin (d / 2) → SimpleGraph V) (M : SimpleGraph V) :
    Prop where
  hamilton : ∀ i, IsHamiltonCycle (C i)
  matching_odd : Odd d → IsPerfectMatching M
  matching_even : Even d → M = ⊥
  /-- every edge of `G` is in one of the parts, and conversely -/
  cover : ∀ x y, G.Adj x y ↔ (∃ i, (C i).Adj x y) ∨ M.Adj x y
  /-- no edge is in two parts -/
  cycles_disjoint : ∀ i j x y, (C i).Adj x y → (C j).Adj x y → i = j
  matching_disjoint : ∀ i x y, (C i).Adj x y → ¬ M.Adj x y

/-- `G` is `d`-regular and has an exact Hamilton decomposition. -/
def HasExactDecomposition (G : SimpleGraph V) (d : ℕ) : Prop :=
  IsRegular G d ∧ ∃ (C : Fin (d / 2) → SimpleGraph V) (M : SimpleGraph V), IsExactDecomposition G d C M

namespace Count

/-- The edges of `G` are partitioned into the cycles of the set `S`, `⌊d / 2⌋` in number, and the matching `M`. -/
structure IsDec (G : SimpleGraph V) (d : ℕ) (S : Set (SimpleGraph V)) (M : SimpleGraph V) : Prop where
  hamilton : ∀ C ∈ S, IsHamiltonCycle C
  card : S.ncard = d / 2
  matching_odd : Odd d → IsPerfectMatching M
  matching_even : Even d → M = ⊥
  /-- every edge of `G` is in one of the parts, and conversely -/
  cover : ∀ x y, G.Adj x y ↔ (∃ C ∈ S, C.Adj x y) ∨ M.Adj x y
  /-- no edge is in two parts -/
  cycles_disjoint : ∀ C ∈ S, ∀ C' ∈ S, ∀ x y, C.Adj x y → C'.Adj x y → C = C'
  matching_disjoint : ∀ C ∈ S, ∀ x y, C.Adj x y → ¬ M.Adj x y

/-- The set of the exact Hamilton decompositions. -/
def decSet (G : SimpleGraph V) (d : ℕ) : Set (Set (SimpleGraph V) × SimpleGraph V) := {p | IsDec G d p.1 p.2}

/-- **The number of exact Hamilton decompositions** of a `d`-regular graph `G`: no order, no orientation, labelled vertices. -/
noncomputable def numDec (G : SimpleGraph V) (d : ℕ) : ℕ := (decSet G d).ncard

/-- There are decompositions, and `|log D(G) - (N d / 2) (log d - 2)| ≤ ε N d`. -/
def CountEstimate (G : SimpleGraph V) (d : ℕ) (ε : ℝ) : Prop :=
  0 < numDec G d ∧ |Real.log (numDec G d) - Nat.card V * d / 2 * (Real.log d - 2)| ≤ ε * (Nat.card V * d)

end Count

namespace Meaning

open SimpleGraph

/-- The sets of edges of the Hamiltonian cycles of `G`. -/
def hamiltonianCycles [DecidableEq V] (G : SimpleGraph V) : Set (Set (Sym2 V)) :=
  {E | ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle ∧ E = {e | e ∈ p.edges}}

/-- The sets of edges of the perfect matchings of `G`. -/
def perfectMatchings (G : SimpleGraph V) : Set (Set (Sym2 V)) := {E | ∃ M : G.Subgraph, M.IsPerfectMatching ∧ E = M.edgeSet}

/-- The partitions `P` of the set of edges of `G` into `⌊d / 2⌋` Hamiltonian cycles and `d % 2` perfect matchings. -/
def exactPartitions [DecidableEq V] (G : SimpleGraph V) (d : ℕ) : Set (Set (Set (Sym2 V))) :=
  {P | (∅ ∉ P ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = G.edgeSet) ∧ (P ∩ hamiltonianCycles G).ncard = d / 2 ∧
    (P \ hamiltonianCycles G).ncard = d % 2 ∧ P \ hamiltonianCycles G ⊆ perfectMatchings G}

/-- **An exact Hamilton decomposition is a partition of the set of edges** into Hamiltonian cycles and at most one perfect matching. -/
theorem hasExactDecomposition_iff [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {d : ℕ} :
    HasExactDecomposition G d ↔ IsRegular G d ∧ (exactPartitions G d).Nonempty := by
  sorry

/-- **`numDec` counts exactly the partitions of the set of edges** (Definition 1.1 of the article). -/
theorem numDec_eq_partitions [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {d : ℕ} :
    Count.numDec G d = (exactPartitions G d).ncard := by
  sorry

end Meaning

/-! ## 2. The graphs -/

/-- The `k`-element subsets of `{0, …, v-1}`. -/
abbrev Subsets (v k : ℕ) : Type := {A : Finset (Fin v) // A.card = k}

/-- The odd graph `K(2k+1, k)`: two `k`-subsets of a `(2k+1)`-set are joined when they are disjoint. (The condition
`X ≠ Y` only matters for `k = 0`.) -/
def oddGraph (k : ℕ) : SimpleGraph (Subsets (2 * k + 1) k) where
  Adj X Y := X ≠ Y ∧ Disjoint X.1 Y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph of the two middle levels `H(2k+1, k)`: the subsets of size `k` or `k+1` of a `(2k+1)`-set, joined when one
is strictly contained in the other. -/
def middleLevels (k : ℕ) : SimpleGraph {A : Finset (Fin (2 * k + 1)) // A.card = k ∨ A.card = k + 1} where
  Adj X Y := X.1 ⊂ Y.1 ∨ Y.1 ⊂ X.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) fun h => h.ne rfl⟩

/-- The generalized Johnson graph `J(v, k, s)`: two `k`-subsets `X, Y` of a `v`-set are joined when `|X \ Y| = s`.
(The condition `X ≠ Y` only matters for `s = 0`.) -/
def johnson (v k s : ℕ) : SimpleGraph (Subsets v k) where
  Adj X Y := X ≠ Y ∧ (X.1 \ Y.1).card = s
  symm := ⟨fun X Y h => ⟨h.1.symm, by
    have h1 := Finset.card_sdiff_add_card_inter X.1 Y.1
    have h2 := Finset.card_sdiff_add_card_inter Y.1 X.1
    rw [Finset.inter_comm, Y.2] at h2
    rw [X.2] at h1
    have := h.2
    omega⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The bipartite double cover: two copies of the vertex set, `(x, a)` and `(y, b)` being joined when `x, y` are
adjacent and the copies `a, b` are different. -/
def doubleCover (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj p q := G.Adj p.1 q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- The degree of `J(v, k, s)`. -/
def johnsonDegree (v k s : ℕ) : ℕ := k.choose s * (v - k).choose s

/-! ## 3. Theorem 1.2: odd graphs and middle levels graphs -/

/-- **All odd graphs with large `k` have an exact Hamilton decomposition.** -/
theorem oddGraphTheorem_unconditional : ∃ k₀ : ℕ, ∀ k ≥ k₀, HasExactDecomposition (oddGraph k) (k + 1) := by
  sorry

/-- **All middle levels graphs with large `k` have an exact Hamilton decomposition.** -/
theorem middleLevelsTheorem_unconditional : ∃ k₀ : ℕ, ∀ k ≥ k₀, HasExactDecomposition (middleLevels k) (k + 1) := by
  sorry

namespace Count

/-- The count for the odd graphs. -/
def OddGraphCounting : Prop := ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, CountEstimate (oddGraph k) (k + 1) ε

/-- The count for the middle levels. -/
def MiddleLevelsCounting : Prop := ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, CountEstimate (middleLevels k) (k + 1) ε

/-- **The number of exact Hamilton decompositions of the odd graphs**: `log D = (N d / 2) (log d - 2 + o(1))`, `d = k + 1`. -/
theorem oddGraphCounting : OddGraphCounting := by
  sorry

/-- **The number of exact Hamilton decompositions of the middle levels graphs.** -/
theorem middleLevelsCounting : MiddleLevelsCounting := by
  sorry

end Count

/-! ## 4. Theorem 1.3: generalized Johnson graphs, for all degrees -/

/-- Generalized Johnson graphs and their bipartite double covers, for `v` large, uniformly in `k` and `s`. In the excluded
case `v = 2k = 2s` the graph is a perfect matching. -/
def JohnsonTheorem : Prop :=
  ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k s : ℕ, 1 ≤ s → s ≤ k → 2 * k ≤ v → ¬ (v = 2 * k ∧ s = k) →
    HasExactDecomposition (johnson v k s) (johnsonDegree v k s) ∧
      HasExactDecomposition (doubleCover (johnson v k s)) (johnsonDegree v k s)

/-- **All generalized Johnson graphs on a large ground set, and their double covers, have an exact Hamilton decomposition.** -/
theorem johnsonTheorem_unconditional : JohnsonTheorem := by
  sorry

namespace CountLarge

open Count

/-- The count for the generalized Johnson graphs and their bipartite double covers, uniformly in `k` and `s`, without any bound on the degree. -/
def JohnsonCountingAll : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k s : ℕ, 1 ≤ s → s ≤ k → 2 * k ≤ v → ¬ (v = 2 * k ∧ s = k) →
    CountEstimate (johnson v k s) (johnsonDegree v k s) ε ∧ CountEstimate (doubleCover (johnson v k s)) (johnsonDegree v k s) ε

/-- **The number of exact Hamilton decompositions of all the generalized Johnson graphs and of their bipartite double covers**, on a large ground set. -/
theorem johnsonCounting_all : JohnsonCountingAll := by
  sorry

end CountLarge

end Decomp

/-! ## 5. The criterion

The hypotheses are inequalities between finite sums: a Poincaré inequality for the spectral gap, and a bound for a bilinear form instead of the norm of a
submatrix. The third hypothesis asks for a random copy of an explicit graph, the pattern, with `8340` places. -/

namespace Realization

open Finset

section Block

variable {α β : Type} [Fintype α] [Fintype β]

/-- `1 - σ₂ ≥ c` for the block `I × J` of `W`, as a Poincaré inequality of the bipartite graph. -/
def HasBlockGap (W : α → β → ℝ) (I : Finset α) (J : Finset β) (c : ℝ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ), ∃ m : ℝ,
    c * (∑ x ∈ I, (f x - m) ^ 2 + ∑ y ∈ J, (g y - m) ^ 2) ≤ ∑ x ∈ I, ∑ y ∈ J, W x y * (f x - g y) ^ 2

/-- `‖W_{S,T}‖_{2→2} ≤ b` (for `b ≥ 0`), as a bound on the bilinear form, without square roots. -/
def LocalNormLE (W : α → β → ℝ) (S : Finset α) (T : Finset β) (b : ℝ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ),
    (∑ x ∈ S, ∑ y ∈ T, W x y * f x * g y) ^ 2 ≤ b ^ 2 * (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2

end Block

open Classical in
/-- Probability of an event under a law given by its masses. -/
noncomputable def prob {Ω : Type} [Fintype Ω] (ν : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ ω, if E ω then ν ω else 0

end Realization

namespace Decomp

open Finset Realization

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The uniform walk on a `d`-regular graph. -/
noncomputable def walkMatrix (G : SimpleGraph V) (d : ℕ) (x y : V) : ℝ := by
  classical exact if G.Adj x y then (d : ℝ)⁻¹ else 0

/-- **Hypotheses on the host.** `G` is `d`-regular; either we work on all the vertices (`I = J = V`), or `G` is bipartite with
parts `I, J`. The block `I × J` of the walk has a polynomial gap in `w` and is dispersed on the sets of polynomial size; the
degree is polynomial in `w`. The thresholds `nn` say from where on the dispersion holds for each exponent.
In the article `gap` is the condition (G1), and `dispersion` is (G2), with `nn` for the threshold function. -/
structure IsHost (a B A : ℝ) (nn : ℕ → ℕ) (w : ℕ) (G : SimpleGraph V) (d : ℕ) (I J : Finset V) : Prop where
  regular : IsRegular G d
  shape : (I = univ ∧ J = univ) ∨ (J = Iᶜ ∧ ∀ x y, G.Adj x y → (x ∈ I ↔ y ∈ J))
  gap : HasBlockGap (walkMatrix G d) I J ((w : ℝ) ^ (-B))
  dispersion : ∀ E : ℕ, nn E ≤ w → ∀ S ⊆ I, ∀ T ⊆ J, (S.card : ℝ) ≤ (w : ℝ) ^ E → (T.card : ℝ) ≤ (w : ℝ) ^ E →
    LocalNormLE (walkMatrix G d) S T ((w : ℝ) ^ (-a))
  degree : (d : ℝ) ≤ (w : ℝ) ^ A

/-- The defect of uniformity `β` on the rows is carried by a flow of size at most `w ^ (-ρ)` relatively to the walk. -/
def TransportRows (W : V → V → ℝ) (I J : Finset V) (s : ℝ) (β : V → ℝ) : Prop :=
  ∃ F : V → V → ℝ, (∀ x ∈ I, ∀ y ∈ J, |F x y| ≤ s * W x y) ∧ (∀ x ∈ I, ∑ y ∈ J, F x y = β x) ∧
    ∀ y ∈ J, ∑ x ∈ I, F x y = 0

end Decomp

namespace Decomp.Pattern

open Finset Realization

/-- The pattern is the graph of Lemma 3.1 of the article, for one choice of the numbering of the wires. It has `8340` places: `(i, false, m)` and `(i, true, m)`, with `m < 10`: the left and the right vertices of the copy `i` of the middle levels graph `M₂`,
`i < 27`. `(i, c, w, r)`: the `r`-th inner vertex, `r < 10`, of the path of the colour `c` on the wire `w`, between the copies `i` and `i + 1`. -/
abbrev Place : Type := (Fin 27 × Bool × Fin 10) ⊕ (Fin 26 × Fin 3 × Fin 10 × Fin 10)

/-- Three disjoint perfect matchings of `M₂`: the colour `c` joins the left vertex `m` and the right vertex `matching c m`. The left vertices are the ten
pairs of `{0, …, 4}` in lexicographic order; the right vertex `m` is the complement of the `m`-th pair. -/
def matching : Fin 3 → Fin 10 → Fin 10 :=
  ![![7, 5, 6, 4, 9, 8, 1, 3, 2, 0], ![8, 9, 4, 5, 2, 3, 7, 6, 0, 1], ![9, 6, 8, 7, 3, 1, 2, 0, 5, 4]]

/-- The left vertices on the ten wires of the colour `1`, in the copies `3 s` and `3 s + 1`. -/
def wiresA : Fin 9 → Fin 10 → Fin 10 :=
  ![![4, 5, 9, 8, 0, 1, 2, 3, 6, 7], ![4, 9, 5, 8, 0, 1, 2, 3, 6, 7], ![4, 9, 8, 5, 0, 1, 2, 3, 6, 7],
    ![4, 9, 8, 0, 5, 1, 2, 3, 6, 7], ![4, 9, 8, 0, 1, 5, 2, 3, 6, 7], ![4, 9, 8, 0, 1, 2, 5, 3, 6, 7],
    ![4, 9, 8, 0, 1, 2, 3, 5, 6, 7], ![4, 9, 8, 0, 1, 2, 3, 6, 5, 7], ![4, 9, 8, 0, 1, 2, 3, 6, 7, 5]]

/-- The left vertices on the ten wires of the colour `1`, in the copy `3 s + 2`. -/
def wiresB : Fin 9 → Fin 10 → Fin 10 :=
  ![![4, 9, 5, 8, 0, 1, 2, 3, 6, 7], ![4, 5, 9, 8, 0, 1, 2, 3, 6, 7], ![4, 5, 8, 9, 0, 1, 2, 3, 6, 7],
    ![4, 5, 8, 0, 9, 1, 2, 3, 6, 7], ![4, 5, 8, 0, 1, 9, 2, 3, 6, 7], ![4, 5, 8, 0, 1, 2, 9, 3, 6, 7],
    ![4, 5, 8, 0, 1, 2, 3, 9, 6, 7], ![4, 5, 8, 0, 1, 2, 3, 6, 9, 7], ![4, 5, 8, 0, 1, 2, 3, 6, 7, 9]]

/-- The left vertex on the wire `w` of the colour `c` in the copy `i`. -/
def left (c : Fin 3) (i : Fin 27) (w : Fin 10) : Fin 10 :=
  if c = 0 then ![6, 8, 9, 0, 1, 2, 3, 4, 5, 7] w
  else if c = 2 then ![4, 6, 5, 0, 1, 2, 3, 7, 8, 9] w
  else if (i : ℕ) % 3 = 2 then wiresB (Fin.ofNat 9 (i / 3)) w
  else wiresA (Fin.ofNat 9 (i / 3)) w

/-- The path of the colour `c` on the wire `w` is `place c 0 w, place c 1 w, …, place c 313 w`. -/
def place (c : Fin 3) (t : ℕ) (w : Fin 10) : Place :=
  if t % 12 = 0 then .inl (Fin.ofNat 27 (t / 12), false, left c (Fin.ofNat 27 (t / 12)) w)
  else if t % 12 = 1 then .inl (Fin.ofNat 27 (t / 12), true, matching c (left c (Fin.ofNat 27 (t / 12)) w))
  else .inr (Fin.ofNat 26 (t / 12), c, w, Fin.ofNat 10 (t % 12 - 2))

/-- The arcs of the pattern: the steps of the thirty paths. -/
def Arc (p q : Place) : Prop := ∃ t < 313, ∃ c w, place c t w = p ∧ place c (t + 1) w = q

/-- The stage of a place: its position on the paths. -/
def stage : Place → ℕ
  | .inl (i, false, _) => 12 * i
  | .inl (i, true, _) => 12 * i + 1
  | .inr (i, _, _, r) => 12 * i + 2 + r

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Hypotheses on the law of the copies of the pattern.** `ν` is a law on the injective maps from the places to the vertices of `G` which send arcs to
edges, the even stages to `I` and the odd stages to `J`.
* An arc of the pattern falls on a given arc of `G` with probability at most `A / (|I| d)`.
* Given the image of a place, each image of another place has probability at most `w ^ (-a)`.
* The image of each place is uniform on `I` or `J`, up to a defect carried by a flow of relative size `w ^ (-ρ)`.
In the article `partner` is the condition (G3), and `arcs`, `uniform_even`, `uniform_odd` are (G4)(a). -/
structure CopyLaw (a A ρ : ℝ) (w : ℕ) (G : SimpleGraph V) (d : ℕ) (I J : Finset V) (ν : (Place → V) → ℝ) : Prop where
  nonneg : ∀ φ, 0 ≤ ν φ
  sum_one : ∑ φ, ν φ = 1
  injective : ∀ φ, ν φ ≠ 0 → Function.Injective φ
  edge : ∀ φ, ν φ ≠ 0 → ∀ p q, Arc p q → G.Adj (φ p) (φ q)
  even : ∀ φ, ν φ ≠ 0 → ∀ p, Even (stage p) → φ p ∈ I
  odd : ∀ φ, ν φ ≠ 0 → ∀ p, Odd (stage p) → φ p ∈ J
  arcs : ∀ p q, Arc p q → ∀ x y, prob ν (fun φ => φ p = x ∧ φ q = y) ≤ A / (I.card * d)
  partner : ∀ p q, p ≠ q → ∀ x y, prob ν (fun φ => φ p = x ∧ φ q = y) ≤ (w : ℝ) ^ (-a) * prob ν fun φ => φ p = x
  uniform_even : ∀ p, Even (stage p) →
    TransportRows (walkMatrix G d) I J ((w : ℝ) ^ (-ρ)) fun x => I.card * prob ν (fun φ => φ p = x) - 1
  uniform_odd : ∀ p, Odd (stage p) →
    TransportRows (fun y x => walkMatrix G d x y) J I ((w : ℝ) ^ (-ρ)) fun y => J.card * prob ν (fun φ => φ p = y) - 1

/-- The scale `w = ⌈log (2N)⌉`, `N` the number of vertices. -/
noncomputable def logScale (V : Type) [Fintype V] : ℕ := ⌈Real.log ((2 * Fintype.card V : ℕ) : ℝ)⌉₊

/-- **The criterion**, when the degree is at most a fixed power `w ^ A` of the scale `w`: existence, and the logarithm of the number of the
decompositions. The thresholds depend on the exponents, on the function `nn` and on `ε`, not on the graph. The number `A` bounds the degree and is also the
constant in the bound for the arcs. -/
def CriterionTheorem : Prop :=
  ∀ a B A ρ : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ A → 0 < ρ → ∀ nn : ℕ → ℕ,
    (∃ N₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V), N₀ ≤ Fintype.card V →
      IsHost a B A nn (logScale V) G d I J → (∃ ν, CopyLaw a A ρ (logScale V) G d I J ν) → HasExactDecomposition G d) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V), N₀ ≤ Fintype.card V →
      IsHost a B A nn (logScale V) G d I J → (∃ ν, CopyLaw a A ρ (logScale V) G d I J ν) → Count.CountEstimate G d ε

/-- **The criterion.** -/
theorem criterion : CriterionTheorem := by
  sorry

end Decomp.Pattern
