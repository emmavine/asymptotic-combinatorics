module

public import SpanningTree.Main

/-!
# The definitions are not degenerate

An infimum over an empty set, the integral of a function which is not integrable, and the inverse of `∞` have default
values in Mathlib.  This file proves that the first two do not occur for the graphs of the theorems, and that the
hypotheses are satisfied by infinite families of graphs.  Other tests are `localConstant_regular` and `zeta3_eq` in
`SpanningTree/Main.lean`, `frieze` and `mst_of_isTree` in `SpanningTree/ConjectureOne.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal NNReal

namespace SpanningTree

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-! ## The minimum over the spanning trees -/

/-- A connected graph has a spanning tree of minimum cost, and `minTreeCost` is its cost. -/
theorem exists_minTree (hG : G.Connected) (c : G.edgeSet → ℝ) :
    ∃ T ≤ G, T.IsTree ∧ minTreeCost G c = treeCost G c T ∧
      ∀ T' ≤ G, T'.IsTree → treeCost G c T ≤ treeCost G c T' := by
  obtain ⟨T₀, h1, h2⟩ := hG.exists_isTree_le
  have : Nonempty {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := ⟨⟨T₀, h1, h2⟩⟩
  obtain ⟨T, hT⟩ := exists_eq_ciInf_of_finite
    (f := fun T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree} => treeCost G c T)
  refine ⟨T.1, T.2.1, T.2.2, hT.symm, fun T' h3 h4 => ?_⟩
  rw [hT]
  exact ciInf_le (Set.finite_range _).bddBelow
    (⟨T', h3, h4⟩ : {T : SimpleGraph V // T ≤ G ∧ T.IsTree})

lemma measurable_minTreeCost (G : SimpleGraph V) : Measurable (minTreeCost G) := by
  unfold minTreeCost treeCost
  refine Measurable.iInf fun T => Finset.measurable_sum _ fun e _ => ?_
  split_ifs
  · exact measurable_pi_apply e
  · exact measurable_const

/-- The cost has a finite mean: the integral which defines `mst` is not a default value. -/
theorem integrable_minTreeCost (hG : G.Connected) : Integrable (minTreeCost G) (uniformCosts G) := by
  have : IsProbabilityMeasure (uniformCosts G) :=
    inferInstanceAs (IsProbabilityMeasure (unif G.edgeSet))
  refine Integrable.of_bound (measurable_minTreeCost G).aestronglyMeasurable
    (Fintype.card G.edgeSet) ?_
  change ∀ᵐ c ∂(unif G.edgeSet), _
  filter_upwards [ae_unif (E := G.edgeSet)] with c hc
  obtain ⟨T, -, -, h, -⟩ := exists_minTree hG c
  rw [h, treeCost, Real.norm_eq_abs, abs_of_nonneg
    (Finset.sum_nonneg fun e _ => by split_ifs; exacts [(hc e).1, le_rfl])]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun e _ => ?_).trans (by simp)
  split_ifs
  exacts [(hc e).2, zero_le_one]

/-! ## The quotient -/

/-- The quotient by the blocks has a spanning tree: the infimum `quotientCost` is over a nonempty finite set. -/
theorem exists_quotientTree (hG : G.Connected) {h : ℕ} (h1 : 1 ≤ h) {r : Setoid V}
    (hr : IsBlockPartition G h r) : ∃ F, IsQuotientTree G r F := by
  have := hG.nonempty
  have hI := MGraph.conn_inner_of_tight h1 (tight_of_blocks hr)
  have hM : ((ofGraph G).quot r).cc Finset.univ = 1 := by
    rw [MGraph.quot_cc hI, MGraph.qcc_univ, ofGraph_connected hG]
  have : Nonempty (Quotient r) := ⟨Quotient.mk r (Classical.arbitrary V)⟩
  obtain ⟨F, hF⟩ := MGraph.exists_spanningTree hM
  exact ⟨F, (isQuotientTree_iff r F).2 hF⟩

lemma measurable_quotientCost (G : SimpleGraph V) (r : Setoid V) : Measurable (quotientCost G r) := by
  unfold quotientCost
  exact Measurable.iInf fun F => Finset.measurable_sum _ fun e _ => measurable_pi_apply e

/-- If all parts are single vertices, the quotient is the graph itself. -/
theorem quotientCost_bot (hG : G.Connected) {c : G.edgeSet → ℝ} (h0 : ∀ e, 0 ≤ c e)
    (h1 : ∀ e, c e ≤ 1) : quotientCost G ⊥ c = minTreeCost G c := by
  have ht : (ofGraph G).Tight 1 (⊥ : Setoid V) := by
    rintro A - - ⟨v, hv, w, hw, hvw⟩
    have hvw : v = w := hvw
    exact absurd (hvw ▸ hv) hw
  have hi : (ofGraph G).inner (⊥ : Setoid V) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun e _ h => ?_
    exact (ofGraph_adj e).ne h
  rw [quotientCost_eq hG le_rfl ht h0 h1, minTreeCost_eq hG h0 h1, hi]
  unfold MGraph.L MGraph.qcc
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h : ∀ (_ : DecidableEq G.edgeSet) (S : Finset G.edgeSet), S ∪ ∅ = S := fun _ S => by ext e; simp
  simp only [h]

/-- If there is only one part, the quotient is a point and costs nothing. -/
theorem quotientCost_top [Nonempty V] (G : SimpleGraph V) (c : G.edgeSet → ℝ) :
    quotientCost G ⊤ c = 0 := by
  have hc : Fintype.card (Quotient (⊤ : Setoid V)) = 1 := by
    refine Fintype.card_eq_one_iff.2 ⟨Quotient.mk _ (Classical.arbitrary V), fun q => ?_⟩
    induction q using Quotient.inductionOn with | _ v
    exact Quotient.sound trivial
  have hs : Subsingleton (Quotient (⊤ : Setoid V)) := Fintype.card_le_one_iff_subsingleton.1 hc.le
  have hne : Nonempty (Quotient (⊤ : Setoid V)) := ⟨Quotient.mk _ (Classical.arbitrary V)⟩
  have hF : IsQuotientTree G ⊤ ∅ :=
    ⟨⟨fun p q => Subsingleton.elim p q ▸ SimpleGraph.Reachable.refl _⟩, by rw [hc]; rfl⟩
  have : Nonempty {F : Finset G.edgeSet // IsQuotientTree G ⊤ F} := ⟨⟨∅, hF⟩⟩
  have h : ∀ F : {F : Finset G.edgeSet // IsQuotientTree G ⊤ F}, ∑ e ∈ F.1, c e = 0 := by
    rintro ⟨F, -, h⟩
    rw [hc] at h
    have h0 : F = ∅ := Finset.card_eq_zero.1 (by omega)
    show ∑ e ∈ F, c e = 0
    rw [h0, Finset.sum_empty]
  unfold quotientCost
  simp_rw [h]
  exact ciInf_const

/-! ## The branching process -/

/-- The mean in the definition of `A(G,d)` is the integral of a measurable function with values in `[0,1]`. -/
theorem integrable_recip (G : SimpleGraph V) (o : V) (m : ℝ≥0) :
    Integrable (fun ξ => ((totalSize G o ξ : ℝ≥0∞)⁻¹).toReal) (childLaw V m) := by
  have hm : Measurable fun n : ℕ∞ => ((n : ℝ≥0∞)⁻¹).toReal := measurable_from_top
  refine Integrable.of_bound (hm.comp (measurable_totalSize G o)).aestronglyMeasurable 1
    (ae_of_all _ fun ξ => ?_)
  have h : (1 : ℝ≥0∞) ≤ (totalSize G o ξ : ℝ≥0∞) := by
    exact_mod_cast one_le_totalSize (G := G) o ξ
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.2 h)

/-- The integral over `x` in the definition of `A(G,d)` is finite when `1 ≤ d ≤ δ`. -/
theorem integrable_meanRecip [Nonempty V] {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ G.minDegree) :
    IntegrableOn (meanRecip G d) (Ioi 0) := meanRecip_integrable hd1 hd

/-! ## Families of graphs which satisfy the hypotheses -/

/-- For every `l`, the complete graph with `l + 1` vertices satisfies the hypotheses of `ConjectureOne` with `r = l` and
`α = 0`. -/
theorem complete_hypotheses (l : ℕ) :
    ∃ G : SimpleGraph (Fin (l + 1)), G = ⊤ ∧
      G.Connected ∧ G.IsEdgeConnected l ∧ (l : ℝ) ≤ G.minDegree ∧ (G.maxDegree : ℝ) ≤ (1 + 0) * l := by
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin (l + 1)), G = ⊤ := ⟨_, rfl⟩
  have hdeg : ∀ v, G.degree v = l := fun v => by
    subst hG
    have := SimpleGraph.IsRegularOfDegree.top (V := Fin (l + 1)) v
    rw [Fintype.card_fin, Nat.add_sub_cancel] at this
    convert this using 2
  have hc := complete_edgeConnected (Fin (l + 1))
  rw [Fintype.card_fin] at hc
  refine ⟨G, hG, hG ▸ SimpleGraph.connected_top, hG ▸ hc, ?_, ?_⟩
  · exact_mod_cast G.le_minDegree_of_forall_le_degree l fun v => (hdeg v).ge
  · have : G.maxDegree ≤ l := G.maxDegree_le_of_forall_degree_le l fun v => (hdeg v).le
    simpa using (by exact_mod_cast this : (G.maxDegree : ℝ) ≤ l)

/-- Graphs which are not regular: the complete graph with `l + 2` vertices minus one edge is `l`-edge-connected, and
satisfies the hypotheses of `HighConnectivity` with `η = 1 / l`. -/
theorem completeMinusEdge_hypotheses (l : ℕ) (hl : 1 ≤ l) :
    ∃ G : SimpleGraph (Fin (l + 2)), G = (⊤ : SimpleGraph (Fin (l + 2))).deleteEdges {s(0, 1)} ∧
      G.Connected ∧ G.IsEdgeConnected l ∧ (G.maxDegree : ℝ) ≤ (1 + 1 / l) * G.minDegree ∧
      G.degree 0 ≠ G.degree (Fin.last (l + 1)) := by
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin (l + 2)),
    G = (⊤ : SimpleGraph (Fin (l + 2))).deleteEdges {s(0, 1)} := ⟨_, rfl⟩
  have hc := complete_edgeConnected (Fin (l + 2))
  rw [Fintype.card_fin] at hc
  have hl' : G.IsEdgeConnected l := by
    intro v w s hs
    have h1 : (s ∪ {s(0, 1)} : Set (Sym2 (Fin (l + 2)))).encard < ((l + 2 - 1 : ℕ) : ℕ∞) := by
      refine (Set.encard_union_le _ _).trans_lt ?_
      rw [Set.encard_singleton]
      have : s.encard ≠ ⊤ := (hs.trans (ENat.natCast_lt_top l)).ne
      lift s.encard to ℕ using this with k hk
      have : k < l := by exact_mod_cast hs
      exact_mod_cast (by omega : k + 1 < l + 2 - 1)
    have h2 := hc v w h1
    rwa [Set.union_comm, ← SimpleGraph.deleteEdges_deleteEdges, ← hG] at h2
  have hcon : G.Connected := by
    refine ⟨fun v w => ?_⟩
    have := hl' v w (s := ∅) (by rw [Set.encard_empty]; exact_mod_cast hl)
    rwa [SimpleGraph.deleteEdges_empty] at this
  have hadj : ∀ v w, G.Adj v w ↔ v ≠ w ∧ s(v, w) ≠ s(0, 1) := by
    intro v w; simp [hG, SimpleGraph.deleteEdges_adj]
  have hmax : G.maxDegree ≤ l + 1 := by
    have := G.maxDegree_lt_card_verts
    rw [Fintype.card_fin] at this; omega
  have hd1 : 1 ≤ G.minDegree := by
    have : Nontrivial (Fin (l + 2)) := inferInstance
    exact G.le_minDegree_of_forall_le_degree 1 fun v => hcon.preconnected.degree_pos_of_nontrivial v
  have hmin := le_minDegree hcon hl' hd1
  refine ⟨G, hG, hcon, hl', ?_, ?_⟩
  · have h1 : (G.maxDegree : ℝ) ≤ l + 1 := by exact_mod_cast hmax
    have h2 : (l : ℝ) ≤ G.minDegree := by exact_mod_cast hmin
    have h3 : (0 : ℝ) < l := by exact_mod_cast hl
    calc (G.maxDegree : ℝ) ≤ l + 1 := h1
      _ = (1 + 1 / l) * l := by field_simp
      _ ≤ (1 + 1 / l) * G.minDegree := by gcongr
  · have h0 : G.degree 0 < l + 1 := by
      have h1 : G.neighborFinset 0 ⊆ (Finset.univ.erase 0).erase 1 := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset, hadj] at hw
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨hw.1.symm, Finset.mem_univ _⟩⟩
        rintro rfl; exact hw.2 rfl
      have h2 := Finset.card_le_card h1
      rw [Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree] at h2
      omega
    have h1 : l + 1 ≤ G.degree (Fin.last (l + 1)) := by
      have h1 : Finset.univ.erase (Fin.last (l + 1)) ⊆ G.neighborFinset (Fin.last (l + 1)) := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset, hadj]
        refine ⟨(Finset.mem_erase.1 hw).1.symm, fun h => ?_⟩
        have : Fin.last (l + 1) ∈ s((0 : Fin (l + 2)), 1) := h ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.1 this with h | h
        · simp [Fin.ext_iff] at h
        · simp [Fin.ext_iff] at h; omega
      have h2 := Finset.card_le_card h1
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        SimpleGraph.card_neighborFinset_eq_degree] at h2
      omega
    omega

/-- For every graph there is a partition to which `Separation` applies. -/
theorem separation_hypotheses (G : SimpleGraph V) (d : ℕ) :
    ∃ r : Setoid V, IsBlockPartition G ⌈Real.sqrt d⌉₊ r := (blocksUnique V G _).exists

end SpanningTree
