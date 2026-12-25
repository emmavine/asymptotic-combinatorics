module

public import HyperTours.Named

/-!
# Two-factors: the switch of two edges, and connected two-factors are tours
-/

@[expose] public section

open Finset

namespace HyperTours
namespace Join

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The graph with edge set `M`. -/
abbrev gE (M : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (M : Set (Sym2 V))

lemma gE_adj {M : Finset (Sym2 V)} {x y : V} : (gE M).Adj x y ↔ s(x, y) ∈ M ∧ x ≠ y := by
  simp [gE]

/-- Reachability is transferred when every edge is replaced by a path. -/
lemma reach_of_adj {H K : SimpleGraph V} (h : ∀ x y, H.Adj x y → K.Reachable x y) {x y : V}
    (hxy : H.Reachable x y) : K.Reachable x y := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact .rfl
  | cons ha _ ih => exact (h _ _ ha).trans ih

/-- A set closed under adjacency is closed under reachability. -/
lemma mem_of_reach {H : SimpleGraph V} {S : Set V} (h : ∀ x y, x ∈ S → H.Adj x y → y ∈ S)
    {x y : V} (hxy : H.Reachable x y) (hx : x ∈ S) : y ∈ S := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact hx
  | cons ha _ ih => exact ih (h _ _ hx ha)

omit [Fintype V] in
lemma ne_of_mem {M : Finset (Sym2 V)} (h : ∀ e ∈ M, e ∈ G.edgeSet) {x y : V}
    (hm : s(x, y) ∈ M) : x ≠ y := (show G.Adj x y from h _ hm).ne

lemma isCycles_of_twoFactor {M : Finset (Sym2 V)} (h : IsTwoFactor G M) : (gE M).IsCycles := by
  intro v _
  have hnb : (gE M).neighborSet v = ↑({u | s(v, u) ∈ M} : Finset V) := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, gE_adj, coe_filter, mem_univ, true_and,
      Set.mem_setOf_eq, and_iff_left_iff_imp]
    exact ne_of_mem h.1
  have hf : ({e ∈ M | v ∈ e} : Finset (Sym2 V))
      = ({u | s(v, u) ∈ M} : Finset V).image fun u => s(v, u) := by
    ext e
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hv
      exact ⟨u, he, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, Sym2.mem_mk_left _ _⟩
  rw [hnb, Set.ncard_coe_finset, ← h.2 v, hf,
    card_image_of_injective _ fun a b h => Sym2.congr_right.1 h]

/-- Removing an edge of a `2`-factor leaves its ends connected. -/
lemma reach_erase {M : Finset (Sym2 V)} (h : IsTwoFactor G M) {a a' : V} (ha : s(a, a') ∈ M) :
    (gE (M.erase s(a, a'))).Reachable a a' := by
  have := (isCycles_of_twoFactor h).reachable_deleteEdges
    (gE_adj.2 ⟨ha, ne_of_mem h.1 ha⟩)
  refine this.mono fun x y hxy => ?_
  rw [SimpleGraph.deleteEdges_adj, gE_adj] at hxy
  rw [gE_adj, mem_erase]
  exact ⟨⟨by simpa using hxy.2, hxy.1.1⟩, hxy.1.2⟩

/-- **The switch.** Two edges `aa'` and `bb'` on different cycles are replaced by `ab` and
`a'b'`: the two cycles become one. -/
lemma switch {M : Finset (Sym2 V)} (h : IsTwoFactor G M) {a a' b b' : V}
    (ha : s(a, a') ∈ M) (hb : s(b, b') ∈ M) (hab : G.Adj a b) (hab' : G.Adj a' b')
    (sep : ¬ (gE M).Reachable a b) :
    let N := (M \ {s(a, a'), s(b, b')}) ∪ {s(a, b), s(a', b')}
    IsTwoFactor G N ∧ (∀ x y, (gE M).Reachable x y → (gE N).Reachable x y) ∧
      (gE N).Reachable a b := by
  intro N
  have haa : a ≠ a' := ne_of_mem h.1 ha
  have hbb : b ≠ b' := ne_of_mem h.1 hb
  have raa : (gE M).Reachable a a' := (gE_adj.2 ⟨ha, haa⟩).reachable
  have rbb : (gE M).Reachable b b' := (gE_adj.2 ⟨hb, hbb⟩).reachable
  have n1 : a ≠ b := fun e => sep (e ▸ .rfl)
  have n2 : a ≠ b' := fun e => sep (e ▸ rbb.symm)
  have n3 : a' ≠ b := fun e => sep (e ▸ raa)
  have n4 : a' ≠ b' := fun e => sep (raa.trans (e ▸ rbb.symm))
  have nab : s(a, b) ∉ M := fun hm => sep (gE_adj.2 ⟨hm, n1⟩).reachable
  have nab' : s(a', b') ∉ M := fun hm =>
    sep (raa.trans ((gE_adj.2 ⟨hm, n4⟩).reachable.trans rbb.symm))
  have hM : ∀ x y, (gE M).Adj x y → (gE N).Reachable x y := by
    have key : ∀ (c c' d d' : V), s(c, c') ∈ M → (¬ (gE M).Reachable c d) →
        (gE ((M.erase s(c, c')).erase s(d, d'))) ≤ gE N →
        (gE M).Reachable d d' → (gE N).Reachable c c' := by
      intro c c' d d' hc hcd hle hdd
      obtain ⟨p⟩ := reach_erase h hc
      have hp : ∀ e ∈ p.edges, e ∈ (gE ((M.erase s(c, c')).erase s(d, d'))).edgeSet := by
        intro e he
        have h1 := p.edges_subset_edgeSet he
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet, gE_adj] at h1 ⊢
          refine ⟨mem_erase.2 ⟨fun hxy => ?_, h1.1⟩, h1.2⟩
          have hx : (gE M).Reachable c x := by
            classical
            have hxs := p.fst_mem_support_of_mem_edges he
            refine ((p.takeUntil x hxs).reachable).mono fun u v huv => ?_
            rw [gE_adj] at huv ⊢
            exact ⟨mem_of_mem_erase huv.1, huv.2⟩
          rcases Sym2.eq_iff.1 hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact hcd hx
          · exact hcd (hx.trans hdd.symm)
      exact ((p.transfer _ hp).reachable).mono hle
    have le1 : gE ((M.erase s(a, a')).erase s(b, b')) ≤ gE N := by
      intro x y hxy
      rw [gE_adj] at hxy ⊢
      refine ⟨mem_union_left _ ?_, hxy.2⟩
      simp only [mem_erase] at hxy
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
      exact ⟨hxy.1.2.2, hxy.1.2.1, hxy.1.1⟩
    have le2 : gE ((M.erase s(b, b')).erase s(a, a')) ≤ gE N := by
      rw [erase_right_comm]; exact le1
    have Raa : (gE N).Reachable a a' := key a a' b b' ha sep le1 rbb
    have Rbb : (gE N).Reachable b b' := key b b' a a' hb (fun r => sep r.symm) le2 raa
    intro x y hxy
    rw [gE_adj] at hxy
    have Rab : (gE N).Reachable a b :=
      (gE_adj.2 ⟨mem_union_right _ (by simp), n1⟩).reachable
    by_cases h1 : s(x, y) = s(a, a')
    · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Raa
      · exact Raa.symm
    by_cases h2 : s(x, y) = s(b, b')
    · rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Rbb
      · exact Rbb.symm
    refine (gE_adj.2 ⟨mem_union_left _ ?_, hxy.2⟩).reachable
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    exact ⟨hxy.1, h1, h2⟩
  refine ⟨⟨?_, ?_⟩, fun x y r => reach_of_adj hM r,
    (gE_adj.2 ⟨mem_union_right _ (by simp), n1⟩).reachable⟩
  · intro e he
    rcases mem_union.1 he with he | he
    · exact h.1 e (mem_sdiff.1 he).1
    · rcases mem_insert.1 he with rfl | he
      · exact hab
      · rw [mem_singleton.1 he]; exact hab'
  · intro v
    -- at `v`, as many edges are removed as added
    set R : Finset (Sym2 V) := {s(a, a'), s(b, b')} with hR
    set A : Finset (Sym2 V) := {s(a, b), s(a', b')} with hA
    have hRM : R ⊆ M := by
      intro e he
      rcases mem_insert.1 he with rfl | he
      · exact ha
      · rwa [mem_singleton.1 he]
    have hd : Disjoint (M \ R) A := by
      rw [disjoint_right]
      intro e he hm
      rcases mem_insert.1 he with rfl | he
      · exact nab (mem_sdiff.1 hm).1
      · rw [mem_singleton.1 he] at hm
        exact nab' (mem_sdiff.1 hm).1
    have hfil : #{e ∈ A | v ∈ e} = #{e ∈ R | v ∈ e} := by
      have two : ∀ p q : Sym2 V, p ≠ q → ¬ (v ∈ p ∧ v ∈ q) →
          #{e ∈ ({p, q} : Finset (Sym2 V)) | v ∈ e} = if v ∈ p ∨ v ∈ q then 1 else 0 := by
        intro p q _ hpq
        rw [filter_insert, filter_singleton]
        by_cases hp : v ∈ p <;> by_cases hq : v ∈ q <;> simp_all
      have e1 : s(a, a') ≠ s(b, b') := by
        rw [Ne, Sym2.eq_iff]; rintro (⟨h, -⟩ | ⟨h, -⟩)
        exacts [n1 h, n2 h]
      have e2 : s(a, b) ≠ s(a', b') := by
        rw [Ne, Sym2.eq_iff]; rintro (⟨h, -⟩ | ⟨h, -⟩)
        exacts [haa h, n2 h]
      rw [hR, hA, two _ _ e1, two _ _ e2]
      · exact if_congr (by simp only [Sym2.mem_iff]; tauto) rfl rfl
      · rintro ⟨h1, h2⟩
        rcases Sym2.mem_iff.1 h1 with e | e <;> rcases Sym2.mem_iff.1 h2 with f | f
        exacts [haa (e.symm.trans f), n2 (e.symm.trans f), n3 (f.symm.trans e),
          hbb (e.symm.trans f)]
      · rintro ⟨h1, h2⟩
        rcases Sym2.mem_iff.1 h1 with e | e <;> rcases Sym2.mem_iff.1 h2 with f | f
        exacts [n1 (e.symm.trans f), n2 (e.symm.trans f), n3 (e.symm.trans f), n4 (e.symm.trans f)]
    have hsub : {e ∈ R | v ∈ e} ⊆ {e ∈ M | v ∈ e} := filter_subset_filter _ hRM
    have hsd : {e ∈ M \ R | v ∈ e} = {e ∈ M | v ∈ e} \ {e ∈ R | v ∈ e} := by
      ext e; simp only [mem_filter, mem_sdiff]; tauto
    change #{e ∈ (M \ R) ∪ A | v ∈ e} = 2
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd), hsd,
      card_sdiff_of_subset hsub, hfil, Nat.sub_add_cancel (card_le_card hsub), h.2 v]

/-- A connected `2`-factor is a tour. -/
lemma isTour_of_twoFactor {M : Finset (Sym2 V)} (h : IsTwoFactor G M) (r : V)
    (conn : ∀ v, (gE M).Reachable r v) : IsTour G M := by
  classical
  have hle : gE M ≤ G := fun x y hxy => h.1 _ (gE_adj.1 hxy).1
  have hsupp : ((gE M).connectedComponentMk r).supp = Set.univ := by
    ext v
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true,
      SimpleGraph.ConnectedComponent.eq]
    exact (conn v).symm
  have hne : ((gE M).neighborSet r).Nonempty := by
    have : 0 < #{e ∈ M | r ∈ e} := by rw [h.2 r]; norm_num
    obtain ⟨e, he⟩ := card_pos.1 this
    obtain ⟨heM, hr⟩ := mem_filter.1 he
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hr
    exact ⟨u, gE_adj.2 ⟨heM, ne_of_mem h.1 heM⟩⟩
  obtain ⟨p, hp, hv⟩ := (isCycles_of_twoFactor h).exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := (gE M).connectedComponentMk r) (v := r) rfl hne
  have hall : ∀ v, v ∈ p.support.tail := by
    intro v
    have hv' : v ∈ p.support := by
      rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hv, hsupp]; trivial
    rw [SimpleGraph.Walk.mem_support_iff] at hv'
    rcases hv' with rfl | hv'
    · exact SimpleGraph.Walk.end_mem_tail_support hp.not_nil
    · exact hv'
  have hc : ∀ v, p.support.tail.count v = 1 := fun v =>
    List.count_eq_one_of_mem hp.support_nodup (hall v)
  refine ⟨r, p.mapLe hle, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
    refine ⟨hp.mapLe hle, fun v => ?_⟩
    rw [SimpleGraph.Walk.support_mapLe_eq_support]; exact hc v
  · rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
    symm
    refine eq_of_subset_of_card_le (fun e he => ?_) ?_
    · have := p.edges_subset_edgeSet (List.mem_toFinset.1 he)
      rw [SimpleGraph.edgeSet_fromEdgeSet] at this
      exact this.1
    have hlen : p.length = Fintype.card V := by
      have h1 : p.support.tail.toFinset = univ := by
        ext v; simp [hall v]
      have h2 := List.toFinset_card_of_nodup hp.support_nodup
      rw [h1, card_univ, List.length_tail, SimpleGraph.Walk.length_support] at h2
      omega
    have hM : #M = Fintype.card V := by
      have h1 : ∑ v : V, #{e ∈ M | v ∈ e} = ∑ e ∈ M, #{v : V | v ∈ e} := by
        exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (v : V) (e : Sym2 V) => v ∈ e)
      have h2 : ∀ e ∈ M, #{v : V | v ∈ e} = 2 := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have : ({v : V | v ∈ s(x, y)} : Finset V) = {x, y} := by
            ext v; simp
          rw [this, card_pair (ne_of_mem h.1 he)]
      rw [sum_congr rfl fun v _ => h.2 v, sum_congr rfl h2, sum_const, sum_const, card_univ,
        smul_eq_mul, smul_eq_mul] at h1
      omega
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, SimpleGraph.Walk.length_edges, hlen, hM]

end Join
end HyperTours
