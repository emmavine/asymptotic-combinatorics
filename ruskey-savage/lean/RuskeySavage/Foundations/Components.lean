module

public import RuskeySavage.Foundations.Definitions
public import RuskeySavage.Foundations.EdgeSets
public import RuskeySavage.Foundations.LinearForests

@[expose] public section

/-!
# Components, pairings, and comparison with Mathlib
-/

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

namespace Components

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma deg_union_le (F G : Finset (Sym2 α)) (v : α) : deg (F ∪ G) v ≤ deg F v + deg G v := by
  unfold deg
  rw [filter_union]
  exact card_union_le _ _

lemma reach_of_pair_mem {F : Finset (Sym2 α)} {a b : α} (h : s(a, b) ∈ F) : Reach F a b := by
  by_cases hab : a = b
  · subst hab; exact Reachable.refl _
  · exact ((SimpleGraph.fromEdgeSet_adj _).2 ⟨by exact_mod_cast h, hab⟩).reachable

lemma reach_transport {F G : Finset (Sym2 α)} (h : ∀ a b, s(a, b) ∈ F → Reach G a b)
    {u w : α} (huw : Reach F u w) : Reach G u w := by
  obtain ⟨p⟩ : (edgeGraph F).Reachable u w := huw
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj p ih =>
    have h1 := ((SimpleGraph.fromEdgeSet_adj _).1 hadj).1
    exact (h _ _ (by exact_mod_cast h1)).trans' ih

lemma reach_closed {F : Finset (Sym2 α)} (W : α → Prop) (hW : ∀ a b, W a → s(a, b) ∈ F → W b)
    {u w : α} (huw : Reach F u w) (hu : W u) : W w := by
  obtain ⟨p⟩ : (edgeGraph F).Reachable u w := huw
  induction p with
  | nil => exact hu
  | cons hadj p ih =>
    have h1 := ((SimpleGraph.fromEdgeSet_adj _).1 hadj).1
    exact ih (hW _ _ hu (by exact_mod_cast h1))

end Components

open Components

namespace Components

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma card_filter_mem_eq_two {e : Sym2 α} (he : ¬ e.IsDiag) :
    (univ.filter (fun v => v ∈ e)).card = 2 := by
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := fun h => he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    have : univ.filter (fun v => v ∈ s(a, b)) = {a, b} := by
      ext v; simp [Sym2.mem_iff]
    rw [this, card_pair hab]

/-- Handshake lemma. -/
lemma sum_deg {F : Finset (Sym2 α)} (hF : IsLoopless F) : ∑ v, deg F v = 2 * F.card := by
  unfold deg
  calc ∑ v, (F.filter (fun e => v ∈ e)).card
      = ∑ v, ∑ e ∈ F, (if v ∈ e then 1 else 0) := by simp only [card_filter]
    _ = ∑ e ∈ F, ∑ v, (if v ∈ e then 1 else 0) := sum_comm
    _ = ∑ e ∈ F, (univ.filter (fun v => v ∈ e)).card := by simp only [card_filter]
    _ = ∑ _e ∈ F, 2 := sum_congr rfl (fun e he => card_filter_mem_eq_two (hF e he))
    _ = 2 * F.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- If all the classes of an equivalence relation meet `S` in an even number of elements, then `S` can be paired
inside the classes. -/
lemma exists_pairing (r : α → α → Prop) [DecidableRel r] (hr : Equivalence r) :
    ∀ S : Finset α, (∀ v ∈ S, Even (S.filter (r v)).card) →
      ∃ P : Finset (Sym2 α), IsPerfectMatchingOn ⊤ S P ∧ ∀ a b, s(a, b) ∈ P → r a b := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · refine ⟨∅, ⟨⟨fun e he => absurd he (notMem_empty e), fun v => by simp [deg]⟩,
        fun v hv => absurd hv (notMem_empty v)⟩, fun a b h => absurd h (notMem_empty _)⟩
    have ha' : a ∈ S.filter (r a) := mem_filter.2 ⟨ha, hr.refl a⟩
    have h2 : 1 < (S.filter (r a)).card := by
      obtain ⟨k, hk⟩ := hS a ha
      have := card_pos.2 ⟨a, ha'⟩
      omega
    obtain ⟨b, hb, hba⟩ := exists_mem_ne h2 a
    obtain ⟨hbS, hab⟩ := mem_filter.1 hb
    have hS'mem : ∀ x, x ∈ (S.erase a).erase b ↔ x ∈ S ∧ x ≠ a ∧ x ≠ b := by
      intro x; simp only [mem_erase]; tauto
    have hS'S : (S.erase a).erase b ⊂ S :=
      ((erase_ssubset (mem_erase.2 ⟨hba, hbS⟩)).trans_subset (erase_subset _ _))
    have hS'even : ∀ v ∈ (S.erase a).erase b,
        Even (((S.erase a).erase b).filter (r v)).card := by
      intro v hv
      have hvS := ((hS'mem v).1 hv).1
      by_cases hva : r v a
      · have hvb : r v b := hr.trans hva hab
        have heq : ((S.erase a).erase b).filter (r v) = ((S.filter (r v)).erase a).erase b := by
          ext x; simp only [mem_filter, mem_erase]; tauto
        have hb' : b ∈ (S.filter (r v)).erase a := mem_erase.2 ⟨hba, mem_filter.2 ⟨hbS, hvb⟩⟩
        have hc1 := card_erase_add_one hb'
        have hc2 := card_erase_add_one (mem_filter.2 ⟨ha, hva⟩ : a ∈ S.filter (r v))
        obtain ⟨k, hk⟩ := hS v hvS
        rw [heq]
        exact ⟨k - 1, by omega⟩
      · have hvb : ¬ r v b := fun h => hva (hr.trans h (hr.symm hab))
        have heq : ((S.erase a).erase b).filter (r v) = S.filter (r v) := by
          ext x
          simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨⟨-, -, hx⟩, hrx⟩; exact ⟨hx, hrx⟩
          · rintro ⟨hx, hrx⟩
            exact ⟨⟨fun h => hvb (h ▸ hrx), fun h => hva (h ▸ hrx), hx⟩, hrx⟩
        rw [heq]; exact hS v hvS
    obtain ⟨P', hP', hP'r⟩ := ih _ hS'S hS'even
    have hP'in : ∀ e ∈ P', ∀ v ∈ e, v ∈ S ∧ v ≠ a ∧ v ≠ b :=
      fun e he v hv => (hS'mem v).1 ((hP'.1.1 e he).2 v hv)
    have hnot : s(a, b) ∉ P' := fun h => (hP'in _ h a (Sym2.mem_mk_left a b)).2.1 rfl
    have hz : ∀ v ∈ s(a, b), deg P' v = 0 := by
      intro v hv
      apply deg_eq_zero_iff.2
      intro e he hve
      have := hP'in e he v hve
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact this.2.1 rfl
      · exact this.2.2 rfl
    refine ⟨insert s(a, b) P', ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro e he
      rcases mem_insert.1 he with rfl | he
      · refine ⟨(SimpleGraph.mem_edgeSet _).2 ((SimpleGraph.top_adj _ _).2 hba.symm), ?_⟩
        intro v hv
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact ha
        · exact hbS
      · exact ⟨(hP'.1.1 e he).1, fun v hv => (hP'in e he v hv).1⟩
    · intro v
      rw [deg_insert hnot]
      by_cases hv : v ∈ s(a, b)
      · rw [ite_eq_left hv, hz v hv]
      · rw [ite_eq_right hv]; have := hP'.1.2 v; omega
    · intro v hv
      rw [deg_insert hnot]
      by_cases hv' : v ∈ s(a, b)
      · rw [ite_eq_left hv', hz v hv']
      · rw [ite_eq_right hv']
        have : v ∈ (S.erase a).erase b :=
          (hS'mem v).2 ⟨hv, fun h => hv' (h ▸ Sym2.mem_mk_left _ _),
            fun h => hv' (h ▸ Sym2.mem_mk_right _ _)⟩
        simpa using hP'.2 v this
    · intro x y hxy
      rcases mem_insert.1 hxy with h | h
      · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hr.symm hab
      · exact hP'r x y h

end Components

namespace Components

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma image_neighborSet {F : Finset (Sym2 α)} (hF : IsLoopless F) (v : α) :
    (fun w => s(v, w)) '' (edgeGraph F).neighborSet v = ↑(F.filter (fun e => v ∈ e)) := by
  ext e
  simp only [Set.mem_image, mem_neighborSet, mem_coe, mem_filter]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have := ((fromEdgeSet_adj _).1 hw).1
    exact ⟨by exact_mod_cast this, Sym2.mem_mk_left _ _⟩
  · rintro ⟨he, hve⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    refine ⟨w, (fromEdgeSet_adj _).2 ⟨by exact_mod_cast he, ?_⟩, rfl⟩
    intro h
    subst h
    exact hF _ he (Sym2.mk_isDiag_iff.2 rfl)

lemma ncard_neighborSet_eq_deg {F : Finset (Sym2 α)} (hF : IsLoopless F) (v : α) :
    ((edgeGraph F).neighborSet v).ncard = deg F v := by
  rw [← Set.ncard_image_of_injective _ (fun a b h => Sym2.congr_right.1 h),
    image_neighborSet hF, Set.ncard_coe_finset]
  rfl

lemma image_toSubgraph_neighborSet {G : SimpleGraph α} {u : α} (p : G.Walk u u) (v : α) :
    (fun w => s(v, w)) '' p.toSubgraph.neighborSet v =
      ↑(p.edges.toFinset.filter (fun e => v ∈ e)) := by
  ext e
  simp only [Set.mem_image, Subgraph.mem_neighborSet, mem_coe, mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨Walk.adj_toSubgraph_iff_mem_edges.1 hw, Sym2.mem_mk_left _ _⟩
  · rintro ⟨he, hve⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    exact ⟨w, Walk.adj_toSubgraph_iff_mem_edges.2 he, rfl⟩

lemma mem_of_mem_edges_edgeGraph {F : Finset (Sym2 α)} {u v : α} (c : (edgeGraph F).Walk u v)
    {e : Sym2 α} (he : e ∈ c.edges) : e ∈ F := by
  have := c.edges_subset_edgeSet he
  rw [edgeGraph, edgeSet_fromEdgeSet] at this
  exact_mod_cast this.1

end Components

/-- The definition of a forest agrees with that of Mathlib. -/
theorem isAcyc_iff_isAcyclic {α : Type*} [Fintype α] [DecidableEq α] {F : Finset (Sym2 α)}
    (hF : IsLoopless F) : IsAcyc F ↔ (edgeGraph F).IsAcyclic := by
  classical
  constructor
  · intro hA u c hc
    have hsub : c.edges.toFinset ⊆ F := fun e he =>
      mem_of_mem_edges_edgeGraph c (List.mem_toFinset.1 he)
    have hne : c.edges.toFinset.Nonempty := by
      cases c with
      | nil => exact absurd rfl hc.ne_nil
      | cons h p =>
        rw [Walk.edges_cons]
        exact ⟨_, List.mem_toFinset.2 (List.mem_cons.2 (Or.inl rfl))⟩
    obtain ⟨v, hv⟩ := hA _ hsub hne
    have hev := (hc.isTrail.even_countP_edges_iff v).2 (fun h => absurd rfl h)
    have hdeg : deg c.edges.toFinset v = c.edges.countP (fun e => v ∈ e) := by
      unfold deg
      have : c.edges.toFinset.filter (fun e => v ∈ e) =
          (c.edges.filter (fun e => decide (v ∈ e))).toFinset := by
        ext e; simp
      rw [this, List.toFinset_card_of_nodup (hc.isTrail.edges_nodup.filter _),
        List.countP_eq_length_filter]
    rw [← hdeg, hv] at hev
    exact absurd hev (by decide)
  · intro hA S hS hSne
    have hGF : edgeGraph S ≤ edgeGraph F := fromEdgeSet_mono (by exact_mod_cast hS)
    have hGa : (edgeGraph S).IsAcyclic := hA.anti hGF
    obtain ⟨e, he⟩ := hSne
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := fun h => hF _ (hS he) (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
      have hadj : (edgeGraph S).Adj a b := (fromEdgeSet_adj _).2 ⟨by exact_mod_cast he, hab⟩
      have : Nonempty α := ⟨a⟩

      obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length (edgeGraph S)
      have hlen : 0 < p.length := by
        have := hmax a b hadj.toWalk (Walk.IsPath.of_adj hadj)
        simp at this
        omega
      have hnil : ¬ p.Nil := Walk.not_nil_iff_lt_length.2 hlen
      have hneigh : ∀ w, (edgeGraph S).Adj u w → w = p.snd := by
        intro w hw
        apply hGa.eq_snd_of_adj_start hp hw
        by_contra hwp
        have := hmax _ _ (Walk.cons hw.symm p) (hp.cons hwp)
        simp at this
      have hus : (edgeGraph S).Adj u p.snd := p.adj_snd hnil
      refine ⟨u, ?_⟩
      rw [deg, card_eq_one]
      refine ⟨s(u, p.snd), ?_⟩
      ext e
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨heS, hue⟩
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hue
        have huw : u ≠ w := fun h => hF _ (hS heS) (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
        rw [hneigh w ((fromEdgeSet_adj _).2 ⟨by exact_mod_cast heS, huw⟩)]
      · rintro rfl
        have := ((fromEdgeSet_adj _).1 hus).1
        exact ⟨by exact_mod_cast this, Sym2.mem_mk_left _ _⟩

/-- The definition of a Hamiltonian cycle agrees with that of Mathlib. -/
theorem isHamCycleOn_iff {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {R : Finset α} (hR : R.Nonempty) {C : Finset (Sym2 α)} :
    IsHamCycleOn G R C ↔ ∃ u ∈ R, ∃ p : G.Walk u u,
      p.IsCycle ∧ (∀ v, v ∈ p.support ↔ v ∈ R) ∧ p.edges.toFinset = C := by
  classical
  constructor
  · rintro ⟨hCe, hC2, hCr⟩
    have hCl : IsLoopless C := fun e he => G.not_isDiag_of_mem_edgeSet (hCe e he).1
    have hdeg0 : ∀ v, v ∉ R → deg C v = 0 := fun v hv =>
      deg_eq_zero_iff.2 (fun e he hve => hv ((hCe e he).2 v hve))
    have hcyc : (edgeGraph C).IsCycles := by
      intro v hv
      rw [ncard_neighborSet_eq_deg hCl]
      by_cases hvR : v ∈ R
      · exact hC2 v hvR
      · have := (Set.ncard_pos (Set.toFinite _)).2 hv
        rw [ncard_neighborSet_eq_deg hCl, hdeg0 v hvR] at this
        exact absurd this (lt_irrefl 0)
    obtain ⟨v, hvR⟩ := hR
    have hnv : ((edgeGraph C).neighborSet v).Nonempty := by
      apply (Set.ncard_pos (Set.toFinite _)).1
      rw [ncard_neighborSet_eq_deg hCl, hC2 v hvR]
      norm_num
    obtain ⟨q, hq, hqv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := (edgeGraph C).connectedComponentMk v) rfl hnv
    have hRclosed : ∀ a b, a ∈ R → s(a, b) ∈ C → b ∈ R :=
      fun a b _ hab => (hCe _ hab).2 b (Sym2.mem_mk_right a b)
    have hsupp : ∀ w, w ∈ q.support ↔ w ∈ R := by
      intro w
      rw [← Walk.mem_verts_toSubgraph, hqv, ConnectedComponent.mem_supp_iff,
        ConnectedComponent.eq]
      constructor
      · intro h
        exact reach_closed (fun x => x ∈ R) hRclosed (Reach.symm' h) hvR
      · intro hw
        exact hCr w hw v hvR
    have hqC : ∀ e ∈ q.edges, e ∈ C := fun e he => mem_of_mem_edges_edgeGraph q he
    have hCq : ∀ e ∈ C, e ∈ q.edges := by
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        have hab : a ≠ b := fun h => hCl _ he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
        have hadj : (edgeGraph C).Adj a b := (fromEdgeSet_adj _).2 ⟨by exact_mod_cast he, hab⟩
        have haR : a ∈ R := (hCe _ he).2 a (Sym2.mem_mk_left a b)
        have heq : q.toSubgraph.neighborSet a = (edgeGraph C).neighborSet a := by
          apply Set.eq_of_subset_of_ncard_le (q.toSubgraph.neighborSet_subset a) _ (Set.toFinite _)
          rw [ncard_neighborSet_eq_deg hCl, hC2 a haR,
            hq.ncard_neighborSet_toSubgraph_eq_two ((hsupp a).2 haR)]
        have : b ∈ q.toSubgraph.neighborSet a := heq ▸ hadj
        exact Walk.adj_toSubgraph_iff_mem_edges.1 this
    have hqG : ∀ e ∈ q.edges, e ∈ G.edgeSet := fun e he => (hCe e (hqC e he)).1
    refine ⟨v, hvR, q.transfer G hqG, (Walk.isCycle_transfer hqG).2 hq, ?_, ?_⟩
    · intro w
      rw [Walk.support_transfer]
      exact hsupp w
    · ext e
      rw [List.mem_toFinset, Walk.edges_transfer]
      exact ⟨hqC e, hCq e⟩
  · rintro ⟨u, huR, p, hp, hsupp, rfl⟩
    refine ⟨fun e he => ⟨p.edges_subset_edgeSet (List.mem_toFinset.1 he), ?_⟩, ?_, ?_⟩
    · intro v hv
      induction e using Sym2.ind with
      | h a b =>
        have he' := List.mem_toFinset.1 he
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact (hsupp _).1 (p.fst_mem_support_of_mem_edges he')
        · exact (hsupp _).1 (p.snd_mem_support_of_mem_edges he')
    · intro v hv
      rw [← hp.ncard_neighborSet_toSubgraph_eq_two ((hsupp v).2 hv),
        ← Set.ncard_image_of_injective _ (fun a b h => Sym2.congr_right.1 h),
        image_toSubgraph_neighborSet, Set.ncard_coe_finset]
      rfl
    · intro a ha b hb
      have hpe : ∀ e ∈ p.edges, e ∈ (edgeGraph p.edges.toFinset).edgeSet := by
        intro e he
        rw [edgeGraph, edgeSet_fromEdgeSet]
        exact ⟨by exact_mod_cast List.mem_toFinset.2 he,
          G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩
      have hreach : ∀ x ∈ R, Reach p.edges.toFinset u x := fun x hx =>
        ⟨(p.transfer _ hpe).takeUntil x (by rw [Walk.support_transfer]; exact (hsupp x).2 hx)⟩
      exact (hreach a ha).symm'.trans' (hreach b hb)

/-- The same comparison on the whole vertex set. -/
theorem isHamCycleOn_univ_iff {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {C : Finset (Sym2 α)} :
    IsHamCycleOn G univ C ↔
      ∃ (u : α) (p : G.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = C := by
  rw [isHamCycleOn_iff univ_nonempty]
  constructor
  · rintro ⟨u, -, p, hp, hsupp, hC⟩
    exact ⟨u, p, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.2
      ⟨hp, fun v => (hsupp v).2 (mem_univ v)⟩, hC⟩
  · rintro ⟨u, p, hp, hC⟩
    exact ⟨u, mem_univ u, p, hp.isCycle, fun v => ⟨fun _ => mem_univ v,
      fun _ => hp.mem_support v⟩, hC⟩

/-- Comparison of `ExtendsToHC` with the Hamiltonian cycles of Mathlib. -/
theorem extendsToHC_iff {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {M : Finset (Sym2 α)} :
    ExtendsToHC G M ↔
      ∃ (u : α) (p : G.Walk u u), p.IsHamiltonianCycle ∧ ∀ e ∈ M, e ∈ p.edges := by
  constructor
  · rintro ⟨C, hC, hMC⟩
    obtain ⟨u, p, hp, rfl⟩ := isHamCycleOn_univ_iff.1 hC
    exact ⟨u, p, hp, fun e he => List.mem_toFinset.1 (hMC he)⟩
  · rintro ⟨u, p, hp, hM⟩
    exact ⟨_, isHamCycleOn_univ_iff.2 ⟨u, p, hp, rfl⟩, fun e he => List.mem_toFinset.2 (hM e he)⟩

end RuskeySavage
