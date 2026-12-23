module

public import RuskeySavage.Foundations.Components
public import RuskeySavage.Foundations.Definitions
public import RuskeySavage.Foundations.EdgeSets
public import RuskeySavage.Foundations.Fink.Companions

@[expose] public section

/-!
# Gluing two sets along a pair that joins them
-/

open SimpleGraph Finset

namespace RuskeySavage.Pairing

open Components

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {X Y : Finset α} {P M N A : Finset (Sym2 α)}

lemma reach_mono {F H : Finset (Sym2 α)} (h : F ⊆ H) {u v : α} (hu : Reach F u v) :
    Reach H u v := reach_transport (fun _ _ he => reach_of_pair_mem (h he)) hu

lemma closed_component (hM : IsMatchingOn G X M) {F : Finset (Sym2 α)} (hs : M ⊆ F)
    (x : α) : ∀ e ∈ M, ∀ u ∈ e, Reach F x u → ∀ v ∈ e, Reach F x v := by
  intro e he u hu hx v hv
  have hl : IsLoopless M := fun _ h => not_isDiag_of_edge (hM.1 _ h).1
  exact hx.trans' (reach_mono hs (reach_of_mem hl he hu hv))

lemma remaining_even (hP : IsPerfectMatchingOn ⊤ (X ∪ Y) P)
    (hM : IsPerfectMatchingOn G X M) (hd : Disjoint X Y) (v : α)
    [DecidablePred (Reach (P ∪ M) v)] : Even (Y.filter (Reach (P ∪ M) v)).card := by
  have h := closed_even hP _ (closed_component hP.1 (subset_union_left : P ⊆ P ∪ M) v)
  have k := closed_even hM _ (closed_component hM.1 (subset_union_right : M ⊆ P ∪ M) v)
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  exact ⟨a-b, by omega⟩

theorem finish (hP : IsPerfectMatchingOn ⊤ (X ∪ Y) P) (hM : IsPerfectMatchingOn G X M)
    (hd : Disjoint X Y) (hy : Patch G Y)
    (hout : ∀ u ∈ X, ∃ v ∈ Y, Reach (P ∪ M) u v) :
    ∃ N, IsPerfectMatchingOn G Y N ∧ Companion G (X ∪ Y) P (M ∪ N) := by
  classical
  have heq : Equivalence (Reach (P ∪ M)) :=
    ⟨fun _ => Reachable.refl _, fun h => h.symm', fun h h' => h.trans' h'⟩
  obtain ⟨B, hB, hBr⟩ := exists_pairing _ heq Y (fun v _ => remaining_even hP hM hd v)
  obtain ⟨N, hN, hNr⟩ := hy.2 B hB
  refine ⟨N, hN, perfect_union hM hN hd, ?_⟩
  have hs : P ∪ M ⊆ P ∪ (M ∪ N) := union_subset_union (Subset.refl _) subset_union_left
  have hout' (v : α) (hv : v ∈ X ∪ Y) : ∃ w ∈ Y, Reach (P ∪ (M ∪ N)) v w := by
    rcases mem_union.mp hv with h | h
    · obtain ⟨w, hw, hr⟩ := hout v h
      exact ⟨w, hw, reach_mono hs hr⟩
    · exact ⟨v, h, Reachable.refl _⟩
  have hr (a b) (he : s(a,b) ∈ B ∪ N) : Reach (P ∪ (M ∪ N)) a b := by
    rcases mem_union.mp he with h | h
    · exact reach_mono hs (hBr _ _ h)
    · exact reach_of_pair_mem (mem_union_right _ (mem_union_right _ h))
  intro u hu v hv
  obtain ⟨u', hu', hru⟩ := hout' u hu
  obtain ⟨v', hv', hrv⟩ := hout' v hv
  exact (hru.trans' (reach_transport hr (hNr u' hu' v' hv'))).trans' hrv.symm'

lemma exits (hP : IsPerfectMatchingOn ⊤ (X ∪ Y) P)
    (ha : IsPerfectMatchingOn ⊤ X A) (hi : inside P X ⊆ A)
    (hm : Companion G X A M) {x y : α} (hx : x ∈ X) (hy : y ∈ Y) (hxy : s(x,y) ∈ P)
    (u : α) (hu : u ∈ X) : ∃ v ∈ Y, Reach (P ∪ M) u v := by
  by_contra! hno
  have hclosed (a b : α) (hr : Reach (P ∪ M) u a) (he : s(a,b) ∈ A ∪ M) :
      Reach (P ∪ M) u b := by
    rcases mem_union.mp he with h | h
    · have hax := (ha.1.1 _ h).2 _ (Sym2.mem_mk_left _ _)
      obtain ⟨w, hw, _, hw'⟩ := exists_mate hP (mem_union_left Y hax)
      have hrw := hr.trans' (reach_of_pair_mem (mem_union_left M hw))
      have hwx := (mem_union.mp hw').resolve_right (fun h => hno w h hrw)
      have he' : s(a,w) ∈ A := by
        apply hi
        refine mem_filter.mpr ⟨hw, fun v hv => ?_⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      have hh := eq_of_deg_le_one (ha.1.2 a) h he' (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      exact hr.trans' (reach_of_pair_mem (mem_union_left _ (hh.symm ▸ hw)))
    · exact hr.trans' (reach_of_pair_mem (mem_union_right _ h))
  have hrx := reach_closed (Reach (P ∪ M) u) hclosed (hm.2 u hu x hx) (Reachable.refl _)
  exact hno y hy (hrx.trans' (reach_of_pair_mem (mem_union_left _ hxy)))

/-- If two disjoint sets are patches and some pair of the pairing joins them, their union has a companion. -/
theorem crossing (hd : Disjoint X Y) (hX : Patch G X) (hY : Patch G Y)
    (hP : IsPerfectMatchingOn ⊤ (X ∪ Y) P)
    {x y : α} (hx : x ∈ X) (hy : y ∈ Y) (hxy : s(x,y) ∈ P) :
    ∃ M, Companion G (X ∪ Y) P M := by
  have hi : IsMatchingOn ⊤ X (inside P X) := by
    refine ⟨fun e he => ⟨(hP.1.1 _ (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩, ?_⟩
    exact fun v => (deg_filter_le _ _ v).trans (hP.1.2 v)
  obtain ⟨A, ha, hs⟩ := complete hX.1 hi
  obtain ⟨M, hm⟩ := hX.2 A ha
  obtain ⟨N, _, hn⟩ := finish hP hm.1 hd hY (exits hP ha hs hm hx hy hxy)
  exact ⟨_, hn⟩

end RuskeySavage.Pairing
