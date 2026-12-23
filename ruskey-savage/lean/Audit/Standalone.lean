module

public import Mathlib

@[expose] public section

/-!
# The asymptotic Ruskey–Savage conjecture, stated with Mathlib only

This file imports nothing but Mathlib. The statement to read is `AsymptoticRuskeySavage` (three definitions). Everything
after it is a proved sanity check. `Audit/Equivalence.lean` proves this statement.
-/

namespace RSAudit

open SimpleGraph

/-! ## The statement -/

/-- The hypercube `Q_n`: words of `n` bits, adjacent when they differ in exactly one bit.
(`fromRel` adds `x ≠ y` and symmetrises; both are automatic here, see `hypercube_adj`.) -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) :=
  SimpleGraph.fromRel fun x y => hammingDist x y = 1

/-- Some Hamiltonian cycle of `Q_n` uses every edge of `E`. -/
def LiesOnHamiltonianCycle (n : ℕ) (E : Set (Sym2 (Fin n → Bool))) : Prop :=
  ∃ (u : Fin n → Bool) (p : (hypercube n).Walk u u), p.IsHamiltonianCycle ∧ ∀ e ∈ E, e ∈ p.edges

/-- For all large `n`, every matching of `Q_n` extends to a Hamiltonian cycle. -/
def AsymptoticRuskeySavage : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M : (hypercube n).Subgraph, M.IsMatching →
    LiesOnHamiltonianCycle n M.edgeSet

/-! ## Sanity checks on the graph -/

theorem hypercube_adj {n : ℕ} (x y : Fin n → Bool) :
    (hypercube n).Adj x y ↔ hammingDist x y = 1 := by
  rw [hypercube, fromRel_adj, hammingDist_comm y x, or_self]
  refine and_iff_right_of_imp fun h hxy => ?_
  subst hxy
  simp at h

instance (n : ℕ) : DecidableRel (hypercube n).Adj := fun x y =>
  decidable_of_iff _ (hypercube_adj x y).symm

/-- `Q_n` has `2^n` vertices. -/
theorem card_vertices (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-- Every vertex of `Q_n` has degree `n`. -/
theorem hypercube_degree (n : ℕ) (x : Fin n → Bool) : (hypercube n).degree x = n := by
  have h : (hypercube n).neighborFinset x =
      Finset.univ.image fun i => Function.update x i (!x i) := by
    ext y
    simp only [mem_neighborFinset, hypercube_adj, Finset.mem_image, Finset.mem_univ, true_and,
      hammingDist, Finset.card_eq_one]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, funext fun j => ?_⟩
      have hj : x j ≠ y j ↔ j = i := by
        simpa using Finset.ext_iff.1 hi j
      by_cases hji : j = i
      · subst hji
        have := hj.2 rfl
        cases hx : x j <;> cases hy : y j <;> simp_all
      · rw [Function.update_of_ne hji]
        by_contra hne
        exact hji (hj.1 hne)
    · rintro ⟨i, rfl⟩
      refine ⟨i, Finset.ext fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
  rw [← card_neighborFinset_eq_degree, h, Finset.card_image_of_injective, Finset.card_univ,
    Fintype.card_fin]
  intro i j hij
  by_contra hne
  have := congrFun hij i
  simp only at this
  rw [Function.update_self, Function.update_of_ne hne] at this
  cases hx : x i <;> simp_all

/-! ## The conclusion is not trivially true -/

/-- In a Hamiltonian cycle every vertex has exactly two neighbours along the cycle. -/
theorem two_cycle_neighbours {n : ℕ} {u v : Fin n → Bool} {p : (hypercube n).Walk u u}
    (hp : p.IsHamiltonianCycle) : (p.toSubgraph.neighborSet v).ncard = 2 :=
  hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)

/-- `Q_0` and `Q_1` have no Hamiltonian cycle: even the empty set does not extend. -/
theorem two_le_of_lies {n : ℕ} {E : Set (Sym2 (Fin n → Bool))} (h : LiesOnHamiltonianCycle n E) :
    2 ≤ n := by
  obtain ⟨u, p, hp, -⟩ := h
  have h2 := two_cycle_neighbours (v := u) hp
  have hle : (p.toSubgraph.neighborSet u).ncard ≤ ((hypercube n).neighborSet u).ncard :=
    Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset u)
  rw [h2, Set.ncard_eq_toFinset_card', Set.toFinset_card, card_neighborSet_eq_degree,
    hypercube_degree] at hle
  exact hle

/-! ## A matching of `Q_2` that extends -/

/-- The two edges of direction `0` of `Q_2`. -/
def twoEdges : (hypercube 2).Subgraph where
  verts := Set.univ
  Adj x y := x 0 ≠ y 0 ∧ x 1 = y 1
  adj_sub {x y} h := by
    rw [hypercube_adj]
    revert h
    revert x y
    decide
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

theorem twoEdges_isMatching : twoEdges.IsMatching := by
  have h : ∀ v : Fin 2 → Bool, ∃! w : Fin 2 → Bool, v 0 ≠ w 0 ∧ v 1 = w 1 := by unfold ExistsUnique; decide
  exact fun v _ => h v

theorem twoEdges_nonempty : s(![false, false], ![true, false]) ∈ twoEdges.edgeSet := by
  change _ ≠ _ ∧ _ = _
  decide

theorem adj2 {x y : Fin 2 → Bool} (h : hammingDist x y = 1) : (hypercube 2).Adj x y :=
  (hypercube_adj x y).2 h

def squareWalk : (hypercube 2).Walk ![false, false] ![false, false] :=
  .cons (adj2 (y := ![true, false]) (by decide)) <|
  .cons (adj2 (y := ![true, true]) (by decide)) <|
  .cons (adj2 (y := ![false, true]) (by decide)) <|
  .cons (adj2 (by decide)) .nil

theorem twoEdges_extends : LiesOnHamiltonianCycle 2 twoEdges.edgeSet := by
  refine ⟨_, squareWalk, ?_, ?_⟩
  · rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one, Walk.isCycle_def,
      Walk.isTrail_def]
    refine ⟨⟨by decide, by simp [squareWalk], by decide⟩, by decide⟩
  · intro e
    induction e using Sym2.ind with
    | h x y =>
      change x 0 ≠ y 0 ∧ x 1 = y 1 → s(x, y) ∈ squareWalk.edges
      revert x y
      decide

/-! ## An edge set of `Q_3` that is not a matching and does not extend -/

/-- The three edges at the vertex `000`. -/
def star : Set (Sym2 (Fin 3 → Bool)) :=
  {s(![false, false, false], ![true, false, false]),
    s(![false, false, false], ![false, true, false]),
    s(![false, false, false], ![false, false, true])}

theorem star_subset_edges : star ⊆ (hypercube 3).edgeSet := by
  rintro e (rfl | rfl | rfl) <;> rw [mem_edgeSet, hypercube_adj] <;> decide

theorem star_not_matching (M : (hypercube 3).Subgraph) (h : star ⊆ M.edgeSet) :
    ¬ M.IsMatching := by
  intro hM
  have h1 : M.Adj ![false, false, false] ![true, false, false] := h (Or.inl rfl)
  have h2 : M.Adj ![false, false, false] ![false, true, false] := h (Or.inr (Or.inl rfl))
  exact absurd (hM.eq_of_adj_left h1 h2) (by decide)

theorem star_not_extends : ¬ LiesOnHamiltonianCycle 3 star := by
  rintro ⟨u, p, hp, h⟩
  have h2 := two_cycle_neighbours (v := ![false, false, false]) hp
  have hsub : ({![true, false, false], ![false, true, false], ![false, false, true]} :
      Set (Fin 3 → Bool)) ⊆ p.toSubgraph.neighborSet ![false, false, false] := by
    rintro w (rfl | rfl | rfl) <;>
      rw [Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges] <;> apply h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h3 := Set.ncard_le_ncard hsub
  rw [h2, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)] at h3
  omega

end RSAudit
