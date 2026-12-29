module

public import Decomp.Count.Order

@[expose] public section

/-!
# What an exact Hamilton decomposition is, in the words of Mathlib

The definitions of `Decomp/Statement.lean` and `Decomp/Count/Statement.lean` describe the parts of a decomposition by their graphs. Here they are
compared with the partitions of the set of edges into Hamiltonian cycles (`SimpleGraph.Walk.IsHamiltonianCycle`) and perfect matchings
(`SimpleGraph.Subgraph.IsPerfectMatching`) of Mathlib.

* `hasExactDecomposition_iff`: `HasExactDecomposition G d` holds if and only if `G` is `d`-regular and there is such a partition.
* `numDec_eq_partitions`: `numDec G d` is the number of these partitions.
* `walks_of_decomposition`: the cycles, as closed walks from any vertex.

This file comes from the tests of the AI agents which audited the formal proof. Nothing here is used by the proof.
-/

namespace Decomp.Meaning

open Decomp.Count SimpleGraph

variable {V : Type}

/-! ## Definitions -/

/-- The sets of edges of the Hamiltonian cycles of `G`. -/
def hamiltonianCycles [DecidableEq V] (G : SimpleGraph V) : Set (Set (Sym2 V)) :=
  {E | ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle ∧ E = {e | e ∈ p.edges}}

/-- The sets of edges of the perfect matchings of `G`. -/
def perfectMatchings (G : SimpleGraph V) : Set (Set (Sym2 V)) := {E | ∃ M : G.Subgraph, M.IsPerfectMatching ∧ E = M.edgeSet}

/-- The partitions `P` of the set of edges of `G` into `⌊d / 2⌋` Hamiltonian cycles and `d % 2` perfect matchings. -/
def exactPartitions [DecidableEq V] (G : SimpleGraph V) (d : ℕ) : Set (Set (Set (Sym2 V))) :=
  {P | (∅ ∉ P ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = G.edgeSet) ∧ (P ∩ hamiltonianCycles G).ncard = d / 2 ∧
    (P \ hamiltonianCycles G).ncard = d % 2 ∧ P \ hamiltonianCycles G ⊆ perfectMatchings G}

/-! ## The cycles are Hamiltonian cycles in the sense of Mathlib -/

theorem edges_of_regular [Fintype V] {G : SimpleGraph V} {d : ℕ} (h : IsRegular G d) :
    2 * G.edgeSet.ncard = Fintype.card V * d := by
  classical
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 : ∀ v, G.degree v = d := fun v => by
    rw [← h v, ← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← h1, Finset.sum_congr rfl fun v _ => h2 v]
  simp

/-- The graph of a part is exactly the set of edges of a Hamiltonian cycle of Mathlib, through any vertex. -/
theorem walk_of_part [Fintype V] [DecidableEq V] {C : SimpleGraph V} (h : IsHamiltonCycle C) (v : V) :
    ∃ p : C.Walk v v, p.IsHamiltonianCycle ∧ C.edgeSet = {e | e ∈ p.edges} := by
  have hcyc : C.IsCycles := fun v _ => h.two_neighbours v
  have hn : (C.neighborSet v).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [h.two_neighbours v]; decide)
  obtain ⟨p, hp, hv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := C.connectedComponentMk v) rfl hn
  have hH : p.IsHamiltonianCycle := by
    refine Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.2 ⟨hp, fun w => ?_⟩
    rw [← Walk.mem_verts_toSubgraph, hv]
    exact ConnectedComponent.sound (h.connected.preconnected w v)
  refine ⟨p, hH, ?_⟩
  have h1 : 2 * C.edgeSet.ncard = Fintype.card V * 2 := edges_of_regular h.two_neighbours
  have h2 : ({e | e ∈ p.edges} : Set (Sym2 V)).ncard = Fintype.card V := by
    rw [← hH.length_eq, ← Walk.length_edges, ← List.toFinset_card_of_nodup hp.edges_nodup, ← Set.ncard_coe_finset]
    congr 1
    ext e; simp
  exact (Set.eq_of_subset_of_ncard_le (fun e he => p.edges_subset_edgeSet he) (by omega) (Set.toFinite _)).symm

/-- An exact decomposition gives `⌊d/2⌋` Hamiltonian cycles of `G` (Mathlib walks), pairwise without common edge. -/
theorem walks_of_decomposition [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ} (h : HasExactDecomposition G d) (v : V) :
    ∃ p : Fin (d / 2) → G.Walk v v, (∀ i, (p i).IsHamiltonianCycle) ∧ ∀ i j, i ≠ j → (p i).edges.Disjoint (p j).edges := by
  obtain ⟨-, C, M, H⟩ := h
  have hle : ∀ i, C i ≤ G := fun i x y hxy => (H.cover x y).2 (.inl ⟨i, hxy⟩)
  choose q hq hqe using fun i => walk_of_part (H.hamilton i) v
  refine ⟨fun i => (q i).mapLe (hle i), fun i => ?_, fun i j hij e h1 h2 => ?_⟩
  · exact (hq i).map (f := Hom.ofLE (hle i)) Function.bijective_id
  · rw [Walk.edges_mapLe_eq_edges] at h1 h2
    have h1 := (q i).edges_subset_edgeSet h1
    have h2 := (q j).edges_subset_edgeSet h2
    induction e with
    | h x y => exact hij (H.cycles_disjoint i j x y h1 h2)

/-! ## The partitions -/

lemma ham_iff [Fintype V] [DecidableEq V] [Nonempty V] {G C : SimpleGraph V} : C.edgeSet ∈ hamiltonianCycles G ↔ IsHamiltonCycle C ∧ C ≤ G := by
  constructor
  · rintro ⟨v, p, hp, he⟩
    have adj : ∀ x y, C.Adj x y ↔ s(x, y) ∈ p.edges := fun x y => by
      rw [← SimpleGraph.mem_edgeSet, he]; rfl
    have hle : C ≤ G := fun x y h => p.edges_subset_edgeSet ((adj x y).1 h)
    refine ⟨⟨?_, fun x => ?_⟩, hle⟩
    · have hsub : ∀ e ∈ p.edges, e ∈ C.edgeSet := fun e h => by rw [he]; exact h
      have reach : ∀ x, C.Reachable v x := fun x => by
        have hx : x ∈ (p.transfer C hsub).support := by
          rw [Walk.support_transfer]; exact hp.mem_support x
        exact ⟨(p.transfer C hsub).takeUntil x hx⟩
      exact ⟨fun x y => (reach x).symm.trans (reach y)⟩
    · have h1 := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support x)
      have h2 : C.neighborSet x = p.toSubgraph.neighborSet x := by
        ext y
        rw [SimpleGraph.mem_neighborSet, Subgraph.mem_neighborSet, adj, ← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet]
      rw [h2]; exact h1
  · rintro ⟨h, hle⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨p, hp, he⟩ := walk_of_part h v
    exact ⟨v, p.mapLe hle, hp.map (f := Hom.ofLE hle) Function.bijective_id, by rw [he, Walk.edges_mapLe_eq_edges]⟩

lemma match_iff {G M : SimpleGraph V} : M.edgeSet ∈ perfectMatchings G ↔ IsPerfectMatching M ∧ M ≤ G := by
  constructor
  · rintro ⟨N, hN, he⟩
    have adj : ∀ x y, M.Adj x y ↔ N.Adj x y := fun x y => by rw [← SimpleGraph.mem_edgeSet, he, Subgraph.mem_edgeSet]
    refine ⟨fun x => ?_, fun x y h => ((adj x y).1 h).adj_sub⟩
    obtain ⟨y, hy, hu⟩ := Subgraph.isPerfectMatching_iff.1 hN x
    rw [Set.ncard_eq_one]
    refine ⟨y, Set.ext fun z => ?_⟩
    rw [SimpleGraph.mem_neighborSet, adj, Set.mem_singleton_iff]
    exact ⟨fun h => hu z h, fun h => h ▸ hy⟩
  · rintro ⟨h, hle⟩
    refine ⟨SimpleGraph.toSubgraph M hle, Subgraph.isPerfectMatching_iff.2 fun x => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := Set.ncard_eq_one.1 (h x)
      have h1 : ∀ z, M.Adj x z ↔ z = y := fun z => by rw [← SimpleGraph.mem_neighborSet, hy, Set.mem_singleton_iff]
      exact ⟨y, (h1 y).2 rfl, fun z hz => (h1 z).1 hz⟩
    · ext e; induction e with | h x y => rfl

/-- A set of edges of `G` is the edge set of a graph. -/
lemma exists_graph {G : SimpleGraph V} {E : Set (Sym2 V)} (h : E ⊆ G.edgeSet) : ∃ C : SimpleGraph V, C.edgeSet = E := by
  refine ⟨SimpleGraph.fromEdgeSet E, ?_⟩
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  exact ⟨fun x => x.1, fun x => ⟨x, fun c => G.not_isDiag_of_mem_edgeSet (h x) c⟩⟩

lemma not_both [Fintype V] [DecidableEq V] [Nonempty V] {M : SimpleGraph V} (h : IsPerfectMatching M) (h' : IsHamiltonCycle M) : False := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have a := h x
  have b := h'.two_neighbours x
  omega

/-- The partition given by a decomposition. -/
def toPart (d : ℕ) (p : Set (SimpleGraph V) × SimpleGraph V) : Set (Set (Sym2 V)) := edgeSet '' p.1 ∪ {E | Odd d ∧ E = p.2.edgeSet}

section
variable [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {d : ℕ}

lemma part_ham {S : Set (SimpleGraph V)} {M : SimpleGraph V} (h : IsDec G d S M) :
    toPart d (S, M) ∩ hamiltonianCycles G = edgeSet '' S ∧ toPart d (S, M) \ hamiltonianCycles G = {E | Odd d ∧ E = M.edgeSet} := by
  have a : ∀ E ∈ edgeSet '' S, E ∈ hamiltonianCycles G := by
    rintro _ ⟨C, hC, rfl⟩
    exact ham_iff.2 ⟨h.hamilton C hC, fun x y e => (h.cover x y).2 (.inl ⟨C, hC, e⟩)⟩
  have b : ∀ E ∈ {E | Odd d ∧ E = M.edgeSet}, E ∉ hamiltonianCycles G := by
    rintro _ ⟨hd, rfl⟩ c
    exact not_both (h.matching_odd hd) (ham_iff.1 c).1
  constructor <;> ext E
  · constructor
    · rintro ⟨e | e, c⟩
      exacts [e, absurd c (b E e)]
    · exact fun e => ⟨.inl e, a E e⟩
  · constructor
    · rintro ⟨e | e, c⟩
      exacts [absurd (a E e) c, e]
    · exact fun e => ⟨.inr e, b E e⟩

/-- **`numDec` counts exactly the partitions of the set of edges** (Definition 1.1 of the article). -/
theorem numDec_eq_partitions : numDec G d = (exactPartitions G d).ncard := by
  refine Set.ncard_congr (fun p _ => toPart d p) ?_ ?_ ?_
  · rintro ⟨S, M⟩ hp
    have h : IsDec G d S M := hp
    obtain ⟨h1, h2⟩ := part_ham h
    have ne : ∀ C : SimpleGraph V, (∃ x y, C.Adj x y) → C.edgeSet ≠ ∅ := fun C ⟨x, y, e⟩ c => by
      have : s(x, y) ∈ C.edgeSet := e
      rw [c] at this; exact this
    have mne : Odd d → ∃ x y, M.Adj x y := fun hd => by
      obtain ⟨x⟩ := ‹Nonempty V›
      obtain ⟨y, hy⟩ := Set.ncard_eq_one.1 (h.matching_odd hd x)
      exact ⟨x, y, by rw [← SimpleGraph.mem_neighborSet, hy]; rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro (⟨C, hC, e⟩ | ⟨hd, e⟩)
      · exact ne C (cyc_edge (h.hamilton C hC)) e
      · exact ne M (mne hd) e.symm
    · rintro E hE E' hE' hne
      refine Set.disjoint_left.2 fun e he he' => hne ?_
      change e ∈ E at he
      change e ∈ E' at he'
      induction e with
      | h x y =>
        rcases hE with ⟨C, hC, rfl⟩ | ⟨hd, rfl⟩ <;> rcases hE' with ⟨C', hC', rfl⟩ | ⟨hd', rfl⟩
        · rw [h.cycles_disjoint C hC C' hC' x y he he']
        · exact absurd he' (h.matching_disjoint C hC x y he)
        · exact absurd he (h.matching_disjoint C' hC' x y he')
        · rfl
    · ext e
      induction e with
      | h x y =>
        rw [SimpleGraph.mem_edgeSet, h.cover]
        constructor
        · rintro ⟨E, ⟨C, hC, rfl⟩ | ⟨hd, rfl⟩, e⟩
          exacts [.inl ⟨C, hC, e⟩, .inr e]
        · rintro (⟨C, hC, e⟩ | e)
          · exact ⟨_, .inl ⟨C, hC, rfl⟩, e⟩
          · refine ⟨_, .inr ⟨?_, rfl⟩, e⟩
            by_contra c
            rw [h.matching_even (Nat.not_odd_iff_even.1 c)] at e
            exact e
    · change (toPart d (S, M) ∩ hamiltonianCycles G).ncard = d / 2
      rw [h1, Set.ncard_image_of_injective _ SimpleGraph.edgeSet_injective, h.card]
    · change (toPart d (S, M) \ hamiltonianCycles G).ncard = d % 2
      rw [h2]
      by_cases hd : Odd d
      · have : {E | Odd d ∧ E = M.edgeSet} = {M.edgeSet} := by ext E; simp [hd]
        rw [this, Set.ncard_singleton, Nat.odd_iff.1 hd]
      · have : {E | Odd d ∧ E = M.edgeSet} = ∅ := by ext E; simp [hd]
        rw [this, Set.ncard_empty, Nat.even_iff.1 (Nat.not_odd_iff_even.1 hd)]
    · change toPart d (S, M) \ hamiltonianCycles G ⊆ perfectMatchings G
      rw [h2]
      rintro _ ⟨hd, rfl⟩
      exact match_iff.2 ⟨h.matching_odd hd, fun x y e => (h.cover x y).2 (.inr e)⟩
  · rintro ⟨S, M⟩ ⟨S', M'⟩ hp hp' e
    have h : IsDec G d S M := hp
    have h' : IsDec G d S' M' := hp'
    obtain ⟨h1, h2⟩ := part_ham h
    obtain ⟨h1', h2'⟩ := part_ham h'
    have e : toPart d (S, M) = toPart d (S', M') := e
    rw [e] at h1 h2
    have eS : S = S' := SimpleGraph.edgeSet_injective.image_injective (h1.symm.trans h1')
    have eM : M = M' := by
      by_cases hd : Odd d
      · have c : M.edgeSet ∈ {E | Odd d ∧ E = M'.edgeSet} := by rw [← h2', h2]; exact ⟨hd, rfl⟩
        exact SimpleGraph.edgeSet_injective c.2
      · rw [h.matching_even (Nat.not_odd_iff_even.1 hd), h'.matching_even (Nat.not_odd_iff_even.1 hd)]
    rw [eS, eM]
  · rintro P ⟨⟨p1, p2, p3⟩, p4, p5, p6⟩
    have sub : ∀ E ∈ P, E ⊆ G.edgeSet := fun E hE => p3 ▸ Set.subset_sUnion_of_mem hE
    have dis : ∀ E ∈ P, ∀ E' ∈ P, ∀ e, e ∈ E → e ∈ E' → E = E' := fun E hE E' hE' e a b => by
      by_contra c; exact Set.disjoint_left.1 (p2 hE hE' c) a b
    set S : Set (SimpleGraph V) := {C | C.edgeSet ∈ P ∩ hamiltonianCycles G} with hS
    have imS : edgeSet '' S = P ∩ hamiltonianCycles G := by
      ext E
      constructor
      · rintro ⟨C, hC, rfl⟩; exact hC
      · intro hE
        obtain ⟨C, rfl⟩ := exists_graph (sub E hE.1)
        exact ⟨C, hE, rfl⟩
    obtain ⟨M, m1, m2, m3⟩ : ∃ M : SimpleGraph V, (Odd d → IsPerfectMatching M) ∧ (Even d → M = ⊥) ∧ {E | Odd d ∧ E = M.edgeSet} = P \ hamiltonianCycles G := by
      by_cases hd : Odd d
      · rw [Nat.odd_iff.1 hd] at p5
        obtain ⟨E, hE⟩ := Set.ncard_eq_one.1 p5
        have hE' : E ∈ P \ hamiltonianCycles G := by rw [hE]; rfl
        obtain ⟨M, rfl⟩ := exists_graph (sub E hE'.1)
        refine ⟨M, fun _ => (match_iff.1 (p6 hE')).1, fun h => absurd hd (Nat.not_odd_iff_even.2 h), ?_⟩
        rw [hE]; ext E; simp [hd]
      · rw [Nat.even_iff.1 (Nat.not_odd_iff_even.1 hd), Set.ncard_eq_zero (Set.toFinite _)] at p5
        refine ⟨⊥, fun h => absurd h hd, fun _ => rfl, ?_⟩
        rw [p5]; ext E; simp [hd]
    have all : toPart d (S, M) = P := by
      unfold toPart
      rw [imS, m3, Set.inter_union_diff]
    have mP : Odd d → M.edgeSet ∈ P \ hamiltonianCycles G := fun hd => by rw [← m3]; exact ⟨hd, rfl⟩
    have modd : ∀ x y, M.Adj x y → Odd d := fun x y e => by
      by_contra c; rw [m2 (Nat.not_odd_iff_even.1 c)] at e; exact e
    refine ⟨(S, M), ?_, all⟩
    refine (⟨fun C hC => (ham_iff.1 hC.2).1, ?_, m1, m2, fun x y => ?_, fun C hC C' hC' x y a b => ?_, fun C hC x y a b => ?_⟩ : IsDec G d S M)
    · rw [← p4, ← imS, Set.ncard_image_of_injective _ SimpleGraph.edgeSet_injective]
    · rw [← SimpleGraph.mem_edgeSet, ← p3, ← all]
      constructor
      · rintro ⟨E, ⟨C, hC, rfl⟩ | ⟨hd, rfl⟩, e⟩
        exacts [.inl ⟨C, hC, e⟩, .inr e]
      · rintro (⟨C, hC, e⟩ | e)
        · exact ⟨_, .inl ⟨C, hC, rfl⟩, e⟩
        · exact ⟨_, .inr ⟨modd x y e, rfl⟩, e⟩
    · exact SimpleGraph.edgeSet_injective (dis _ hC.1 _ hC'.1 s(x, y) a b)
    · have hm := mP (modd x y b)
      have := dis _ hC.1 _ hm.1 s(x, y) a b
      exact hm.2 (this ▸ hC.2)

/-- **An exact Hamilton decomposition is a partition of the set of edges** into Hamiltonian cycles and at most one perfect matching. -/
theorem hasExactDecomposition_iff : HasExactDecomposition G d ↔ IsRegular G d ∧ (exactPartitions G d).Nonempty := by
  have key : ∀ hG : IsRegular G d, HasExactDecomposition G d ↔ (exactPartitions G d).Nonempty := fun hG => by
    rw [← numDec_pos_iff hG, numDec_eq_partitions, Set.ncard_pos (Set.toFinite _)]
  exact ⟨fun h => ⟨h.1, (key h.1).1 h⟩, fun h => (key h.1).2 h.2⟩

/-- `IsRegular` is the notion of Mathlib. -/
theorem isRegular_iff [DecidableRel G.Adj] : IsRegular G d ↔ G.IsRegularOfDegree d := by
  refine forall_congr' fun v => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]

end

end Decomp.Meaning
