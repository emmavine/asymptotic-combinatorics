module

public import Mathlib

@[expose] public section

/-!
# Exact Hamilton decompositions: definitions and final statements

Only Mathlib is used here. A finite graph `G`, regular of degree `d`, has an *exact Hamilton decomposition* when its
edge set is partitioned into `⌊d / 2⌋` Hamilton cycles and, if `d` is odd, one perfect matching.

The graphs are
* the odd graph: `k`-subsets of `{1, …, 2k+1}`, joined when they are disjoint;
* the graph of the two middle levels: subsets of size `k` or `k+1` of the same set, joined by strict inclusion;
* the generalized Johnson graph `J(v,k,s)`: `k`-subsets `X, Y` of a `v`-set, joined when `|X \ Y| = s`;
* the bipartite double cover of a graph.
The theorems are recorded as propositions; they are not proved in this file.
-/

namespace Decomp

variable {V : Type}

/-! ## Decompositions -/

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

/-! ## The graphs -/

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

/-! ## The final statements -/

/-- Odd graphs, large `k`. -/
def OddGraphTheorem : Prop := ∃ k₀ : ℕ, ∀ k ≥ k₀, HasExactDecomposition (oddGraph k) (k + 1)

/-- Middle levels, large `k`. -/
def MiddleLevelsTheorem : Prop := ∃ k₀ : ℕ, ∀ k ≥ k₀, HasExactDecomposition (middleLevels k) (k + 1)

/-- Generalized Johnson graphs and their bipartite double covers, for `v` large, uniformly in `k` and `s`. In the excluded
case `v = 2k = 2s` the graph is a perfect matching. -/
def JohnsonTheorem : Prop :=
  ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k s : ℕ, 1 ≤ s → s ≤ k → 2 * k ≤ v → ¬ (v = 2 * k ∧ s = k) →
    HasExactDecomposition (johnson v k s) (johnsonDegree v k s) ∧
      HasExactDecomposition (doubleCover (johnson v k s)) (johnsonDegree v k s)

/-! ## First checks -/

/-- The odd graph is the generalized Johnson graph `J(2k+1, k, k)`. -/
theorem oddGraph_eq_johnson (k : ℕ) : oddGraph k = johnson (2 * k + 1) k k := by
  ext X Y
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    rw [Finset.sdiff_eq_self_of_disjoint h, X.2]
  · intro h
    have h1 : X.1 \ Y.1 = X.1 := Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by rw [h, X.2])
    exact Finset.sdiff_eq_self_iff_disjoint.1 h1

theorem johnsonDegree_odd (k : ℕ) : johnsonDegree (2 * k + 1) k k = k + 1 := by
  have : 2 * k + 1 - k = k + 1 := by omega
  simp [johnsonDegree, this]

/-- The Johnson theorem contains the theorem on odd graphs. -/
theorem oddGraphTheorem_of_johnson (h : JohnsonTheorem) : OddGraphTheorem := by
  obtain ⟨v₀, h⟩ := h
  refine ⟨v₀ + 1, fun k hk => ?_⟩
  have := (h (2 * k + 1) (by omega) k k (by omega) le_rfl (by omega) (by omega)).1
  rwa [johnsonDegree_odd, ← oddGraph_eq_johnson] at this

/-- A graph with an exact decomposition of degree at least two is connected. -/
theorem HasExactDecomposition.connected {G : SimpleGraph V} {d : ℕ} (h : HasExactDecomposition G d) (hd : 2 ≤ d) :
    G.Connected := by
  obtain ⟨-, C, M, h⟩ := h
  have h0 : 0 < d / 2 := by omega
  exact (h.hamilton ⟨0, h0⟩).connected.mono fun x y hxy => (h.cover x y).2 (Or.inl ⟨_, hxy⟩)

end Decomp
