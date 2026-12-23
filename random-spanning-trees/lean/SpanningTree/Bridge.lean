module

public import SpanningTree.Statement
public import SpanningTree.Mean

/-!
# From simple graphs to multigraphs
-/

@[expose] public section

open MeasureTheory
open scoped Classical

namespace SpanningTree

universe u
variable {V : Type u} [Fintype V]

/-- The multigraph of a simple graph; an arbitrary orientation of every edge is chosen. -/
noncomputable def ofGraph (G : SimpleGraph V) : MGraph V G.edgeSet where
  src e := (Quot.out (e : Sym2 V)).1
  tgt e := (Quot.out (e : Sym2 V)).2

variable {G : SimpleGraph V}

lemma ofGraph_mk (e : G.edgeSet) : s((ofGraph G).src e, (ofGraph G).tgt e) = (e : Sym2 V) :=
  Quot.out_eq (e : Sym2 V)

lemma ofGraph_adj (e : G.edgeSet) : G.Adj ((ofGraph G).src e) ((ofGraph G).tgt e) := by
  rw [← SimpleGraph.mem_edgeSet, ofGraph_mk]; exact e.2

lemma ofGraph_simple : (ofGraph G).Simple := by
  refine ⟨fun e => (ofGraph_adj e).ne, fun e f h => ?_⟩
  dsimp only at h
  rw [ofGraph_mk, ofGraph_mk] at h
  exact Subtype.ext h

lemma ofGraph_deg (v : V) : (ofGraph G).deg v = G.degree v := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  unfold MGraph.deg
  refine Finset.card_bij (fun e _ => (e : Sym2 V)) (fun e he => ?_)
    (fun e _ f _ h => Subtype.ext h) (fun x hx => ?_)
  · rw [SimpleGraph.mem_incidenceFinset]
    refine ⟨e.2, ?_⟩
    rw [← ofGraph_mk e, Sym2.mem_iff]
    have := (Finset.mem_filter.1 he).2
    simp only [MGraph.Crosses, Finset.mem_singleton] at this
    by_contra h
    push Not at h
    exact this ⟨fun h' => absurd h'.symm h.1, fun h' => absurd h'.symm h.2⟩
  · rw [SimpleGraph.mem_incidenceFinset] at hx
    refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
    have h1 := hx.2
    have h2 : s((ofGraph G).src ⟨x, hx.1⟩, (ofGraph G).tgt ⟨x, hx.1⟩) = x := ofGraph_mk ⟨x, hx.1⟩
    have h3 := (ofGraph_simple (G := G)).1 ⟨x, hx.1⟩
    rw [← h2, Sym2.mem_iff] at h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MGraph.Crosses, Finset.mem_singleton]
    rcases h1 with h1 | h1
    · exact fun h => h3 (h1.symm.trans (h.1 h1.symm).symm)
    · exact fun h => h3 ((h.2 h1.symm).trans h1)

lemma reachable_le {T : SimpleGraph V} {r : Setoid V} (h : ∀ a b, T.Adj a b → r a b) {v w : V}
    (hvw : T.Reachable v w) : r v w := by
  obtain ⟨p⟩ := hvw
  induction p with
  | nil => exact r.refl' _
  | cons h' _ ih => exact r.trans' (h _ _ h') ih

lemma cc_eq_one [Nonempty V] {E : Type*} [Fintype E] {M : MGraph V E} {S : Finset E} :
    M.cc S = 1 ↔ ∀ v w, M.conn S v w := by
  rw [MGraph.cc_eq_card, Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨q, hq⟩ v w
    exact Quotient.exact ((hq (Quotient.mk _ v)).trans (hq (Quotient.mk _ w)).symm)
  · intro h
    refine ⟨Quotient.mk _ (Classical.arbitrary V), fun q => ?_⟩
    induction q using Quotient.inductionOn with | _ v
    exact Quotient.sound (h _ _)

/-- Edges of `G` that belong to `T`. -/
noncomputable def edgesOf (G T : SimpleGraph V) : Finset G.edgeSet :=
  Finset.univ.filter fun e => (e : Sym2 V) ∈ T.edgeSet

lemma conn_edgesOf {T : SimpleGraph V} (hT : T ≤ G) (hc : T.Preconnected) (v w : V) :
    (ofGraph G).conn (edgesOf G T) v w := by
  refine reachable_le (fun a b hab => ?_) (hc v w)
  let e : G.edgeSet := ⟨s(a, b), hT hab⟩
  have he : e ∈ edgesOf G T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩
  have h1 := MGraph.conn_edge (M := ofGraph G) he
  have h2 : s((ofGraph G).src e, (ofGraph G).tgt e) = s(a, b) := ofGraph_mk e
  rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rwa [h3, h4] at h1
  · rw [h3, h4] at h1; exact Setoid.symm' _ h1

lemma ofGraph_connected (hG : G.Connected) : (ofGraph G).cc Finset.univ = 1 := by
  have := hG.nonempty
  rw [cc_eq_one]
  intro v w
  exact MGraph.conn_mono (Finset.subset_univ _) (conn_edgesOf le_rfl hG.preconnected v w)

lemma ofGraph_cutBound {l : ℕ} (hG : G.IsEdgeConnected l) : (ofGraph G).CutBound l := by
  intro A hA hne
  by_contra hlt
  push Not at hlt
  let F := Finset.univ.filter ((ofGraph G).Crosses A)
  let s : Set (Sym2 V) := (fun e : G.edgeSet => (e : Sym2 V)) '' (F : Set G.edgeSet)
  have hs : s.encard < l := by
    refine lt_of_le_of_lt (Set.encard_image_le _ _) ?_
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hlt
  have hp := SimpleGraph.isEdgeConnected_iff.1 hG hs
  obtain ⟨v, hv⟩ := hA
  obtain ⟨w, hw⟩ : ∃ w, w ∉ A := by
    by_contra h; push Not at h; exact hne (Finset.eq_univ_iff_forall.2 h)
  have h1 : Setoid.ker (fun x => x ∈ A) v w := by
    refine reachable_le (fun a b hab => ?_) (hp v w)
    rw [SimpleGraph.deleteEdges_adj] at hab
    let e : G.edgeSet := ⟨s(a, b), hab.1⟩
    have he : e ∉ F := fun h => hab.2 ⟨e, h, rfl⟩
    have h2 : s((ofGraph G).src e, (ofGraph G).tgt e) = s(a, b) := ofGraph_mk e
    have h3 : (ofGraph G).src e ∈ A ↔ (ofGraph G).tgt e ∈ A := by
      by_contra h; exact he (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rcases Sym2.eq_iff.1 h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [h4, h5] at h3; exact propext h3
    · rw [h4, h5] at h3; exact propext h3.symm
  have h2 : (v ∈ A) = (w ∈ A) := h1
  exact hw (h2 ▸ hv)

lemma treeCost_eq (c : G.edgeSet → ℝ) (T : SimpleGraph V) :
    treeCost G c T = ∑ e ∈ edgesOf G T, c e := by
  unfold treeCost edgesOf; rw [Finset.sum_filter]

/-- Kruskal's formula for simple graphs. -/
theorem minTreeCost_eq (hG : G.Connected) {c : G.edgeSet → ℝ} (h0 : ∀ e, 0 ≤ c e)
    (h1 : ∀ e, c e ≤ 1) : minTreeCost G c = (ofGraph G).L c := by
  have := hG.nonempty
  obtain ⟨F, hF, hcost⟩ := MGraph.exists_tree_cost_eq h0 h1 (ofGraph_connected hG)
  let T : SimpleGraph V := SimpleGraph.fromEdgeSet {x | ∃ e ∈ F, (e : Sym2 V) = x}
  have hTe : T.edgeSet = {x | ∃ e ∈ F, (e : Sym2 V) = x} := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    rintro x ⟨e, _, rfl⟩ hd
    exact G.not_isDiag_of_mem_edgeSet e.2 hd
  have hTG : T ≤ G := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet, hTe]
    rintro x ⟨e, _, rfl⟩; exact e.2
  have hFT : edgesOf G T = F := by
    ext e
    simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and, hTe, Set.mem_setOf_eq]
    exact ⟨fun ⟨f, hf, h⟩ => Subtype.ext h ▸ hf, fun h => ⟨e, h, rfl⟩⟩
  have hTc : T.Connected := by
    refine ⟨fun v w => ?_⟩
    have h2 : (ofGraph G).conn F ≤ T.reachableSetoid := MGraph.conn_le fun e he => by
      refine SimpleGraph.Adj.reachable ?_
      rw [← SimpleGraph.mem_edgeSet, ofGraph_mk, hTe]; exact ⟨e, he, rfl⟩
    exact h2 (cc_eq_one.1 hF.1 v w)
  have hTt : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hTc, ?_⟩
    have h3 : Nat.card T.edgeSet = F.card := by
      rw [hTe]
      have : {x | ∃ e ∈ F, (e : Sym2 V) = x}
          = ((F.image fun e : G.edgeSet => (e : Sym2 V) : Finset (Sym2 V)) : Set (Sym2 V)) := by
        ext x; simp
      rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Finset.card_image_of_injective _ Subtype.val_injective]
    rw [h3, hF.2, Nat.card_eq_fintype_card]
  have hlow : ∀ T' : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}, (ofGraph G).L c ≤ treeCost G c T' := by
    rintro ⟨T', hT', hT''⟩
    rw [treeCost_eq]
    exact MGraph.L_le_of_connects h0 h1
      (cc_eq_one.2 (conn_edgesOf hT' hT''.connected.preconnected))
  have : Nonempty {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := ⟨⟨T, hTG, hTt⟩⟩
  refine le_antisymm ?_ (le_ciInf hlow)
  refine (ciInf_le ⟨_, Set.forall_mem_range.2 hlow⟩ ⟨T, hTG, hTt⟩).trans (le_of_eq ?_)
  rw [treeCost_eq, hFT, hcost]

lemma ae_unif {E : Type*} [Fintype E] : ∀ᵐ c ∂(unif E), ∀ e, 0 ≤ c e ∧ c e ≤ 1 := by
  rw [ae_all_iff]
  intro e
  have h1 : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ x ∧ x ≤ 1 :=
    ae_restrict_mem measurableSet_Icc
  exact (measurePreserving_eval (fun _ : E => volume.restrict (Set.Icc (0 : ℝ) 1)) e).quasiMeasurePreserving.ae h1

theorem mst_eq (hG : G.Connected) : mst G = (ofGraph G).EL := by
  unfold MGraph.EL
  rw [← MGraph.integral_L]
  refine integral_congr_ae ?_
  filter_upwards [ae_unif (E := G.edgeSet)] with c hc
  exact minTreeCost_eq hG (fun e => (hc e).1) (fun e => (hc e).2)

end SpanningTree
