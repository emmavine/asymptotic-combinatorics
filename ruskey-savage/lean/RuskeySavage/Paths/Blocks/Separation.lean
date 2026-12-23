module

public import RuskeySavage.Paths.OneRegion
public import RuskeySavage.Paths.Marks.Draw

@[expose] public section

/-!
# The block law lemma, separation inside a block and addition of chords

* `acyc_add`: adding to a subforest at most one chord per component, between separated ends, gives a forest.
* `exists_cut`: if the removal of all the edges of `F` separates `u` from `v`, one edge of `F` suffices.
* `sep_of_near`: removing the edges of `F` at an interior position and at its partner isolates its pair.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Pl

open Finset SimpleGraph RuskeySavage Mk

section Generic

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma reach_mono {H H' : Finset (Sym2 α)} (h : H' ⊆ H) {u v : α} (hr : Reach H' u v) : Reach H u v :=
  Reachable.mono (fromEdgeSet_mono (by exact_mod_cast h)) hr

/-- Adding one edge between separated vertices keeps a forest. -/
lemma acyc_insert {H : Finset (Sym2 α)} (hl : IsLoopless H) (hH : IsAcyc H) {u v : α} (huv : u ≠ v)
    (hr : ¬ Reach H u v) : IsAcyc (insert s(u, v) H) := by
  have hl' : IsLoopless (insert s(u, v) H) := fun e he => by
    rcases mem_insert.1 he with rfl | he
    · rw [Sym2.mk_isDiag_iff]; exact huv
    · exact hl e he
  rw [isAcyc_iff_isAcyclic hl'] 
  have h1 := (isAcyc_iff_isAcyclic hl).1 hH
  have h2 := h1.sup_edge_of_not_reachable hr
  refine h2.anti ?_
  intro a b hab
  rw [edgeGraph, fromEdgeSet_adj] at hab
  rw [sup_adj]
  obtain ⟨h3, h4⟩ := hab
  rcases mem_insert.1 (by exact_mod_cast h3 : s(a, b) ∈ insert s(u, v) H) with h5 | h5
  · right; rw [edge_adj]; exact ⟨by
      rcases Sym2.eq_iff.1 h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp, h4⟩
  · left; rw [edgeGraph, fromEdgeSet_adj]; exact ⟨by exact_mod_cast h5, h4⟩

/-- **At most one chord per component**, between ends separated in the subforest. -/
theorem acyc_add {H H' A : Finset (Sym2 α)} (hl : IsLoopless H) (hH' : H' ⊆ H) (hac : IsAcyc H')
    (hA : ∀ u v, s(u, v) ∈ A → u ≠ v ∧ Reach H u v ∧ ¬ Reach H' u v)
    (hA1 : ∀ u v u' v', s(u, v) ∈ A → s(u', v') ∈ A → s(u, v) ≠ s(u', v') → ¬ Reach H u u') :
    IsAcyc (H' ∪ A) := by
  have hl' : IsLoopless H' := hl.mono hH'
  induction A using Finset.induction_on with
  | empty => rwa [union_empty]
  | @insert e A he ih =>
    have hih := ih (fun u v h => hA u v (mem_insert_of_mem h))
      fun u v u' v' h h' => hA1 u v u' v' (mem_insert_of_mem h) (mem_insert_of_mem h')
    induction e using Sym2.ind with
    | h u v =>
      obtain ⟨huv, hr, hr'⟩ := hA u v (mem_insert_self _ _)
      rw [union_insert]
      refine acyc_insert (fun e he' => ?_) hih huv fun hcon => ?_
      · rcases mem_union.1 he' with h | h
        · exact hl' e h
        · induction e using Sym2.ind with
          | h a b => rw [Sym2.mk_isDiag_iff]; exact (hA a b (mem_insert_of_mem h)).1
      · -- the component of `u` meets no other chord
        refine hr' (Components.reach_closed (fun x => Reach H' u x) (fun a b ha hab => ?_) hcon (Reachable.refl _))
        rcases mem_union.1 hab with h | h
        · exact ha.trans' (Components.reach_of_pair_mem h)
        · have hne : s(u, v) ≠ s(a, b) := fun h' => he (h' ▸ h)
          exact absurd (reach_mono hH' ha) (hA1 u v a b (mem_insert_self _ _) (mem_insert_of_mem h) hne)

/-- One edge suffices to separate. -/
theorem exists_cut {H F : Finset (Sym2 α)} (hH : IsLoopless H) (hac : IsAcyc H) {u v : α}
    (hr : Reach H u v) (hF : ¬ Reach (H \ F) u v) : ∃ g ∈ F, g ∈ H ∧ ¬ Reach (H \ {g}) u v := by
  classical
  obtain ⟨p⟩ := id hr
  set q := p.toPath with hq
  -- the path uses an edge of `F`
  have hex : ∃ g ∈ F, g ∈ q.1.edges := by
    by_contra hcon
    push Not at hcon
    refine hF ⟨q.1.transfer _ fun e he => ?_⟩
    have h1 := Walk.edges_subset_edgeSet q.1 he
    rw [edgeGraph, edgeSet_fromEdgeSet] at h1 ⊢
    exact ⟨mem_coe.2 (mem_sdiff.2 ⟨mem_coe.1 h1.1, fun h => hcon e h he⟩), h1.2⟩
  obtain ⟨g, hgF, hg⟩ := hex
  have hgH : g ∈ H := by
    have h1 := Walk.edges_subset_edgeSet q.1 hg
    rw [edgeGraph, edgeSet_fromEdgeSet] at h1
    exact h1.1
  refine ⟨g, hgF, hgH, fun ⟨w⟩ => ?_⟩
  -- a path that avoids `g` would be another path
  have hle : edgeGraph (H \ {g}) ≤ edgeGraph H :=
    fromEdgeSet_mono (by exact_mod_cast sdiff_subset)
  have h2 := ((isAcyc_iff_isAcyclic hH).1 hac).path_unique q
    ⟨w.toPath.1.mapLe hle, w.toPath.2.mapLe hle⟩
  rw [h2] at hg
  simp only [Walk.edges_mapLe_eq_edges] at hg
  have h6 := Walk.edges_subset_edgeSet w.toPath.1 hg
  rw [edgeGraph, edgeSet_fromEdgeSet] at h6
  exact (mem_sdiff.1 (mem_coe.1 h6.1)).2 (mem_singleton_self g)

end Generic

variable {n : ℕ} {M F : Finset (Sym2 (V n))}

/-- Removing the edges of `F` at `u` and at its partner isolates the pair of `u`. -/
lemma sep_of_near (hM : ∀ v, deg M v ≤ 1) {R : Finset (Sym2 (V n))} {u v : V n} (hR : near M F u ⊆ R)
    (huv : u ≠ v) (he : s(u, v) ∉ M) : ¬ Reach ((M ∪ F) \ R) u v := fun h => by
  have h1 : ∀ w, (w = u ∨ s(u, w) ∈ M) → ∀ e ∈ (M ∪ F) \ R, w ∈ e → e ∈ M := fun w hw e he hwe => by
    obtain ⟨h2, h3⟩ := mem_sdiff.1 he
    rcases mem_union.1 h2 with h2 | h2
    · exact h2
    · exact absurd (hR (mem_near.2 ⟨h2, w, hwe, hw⟩)) h3
  rcases reach_marked hM (h1 u (Or.inl rfl)) (fun w hw => h1 w (Or.inr hw)) h with h2 | h2
  · exact huv h2.symm
  · exact he h2

/-- After this removal, `u` has at most its prescription. -/
lemma deg_of_near (hM : ∀ v, deg M v ≤ 1) {R : Finset (Sym2 (V n))} {u : V n} (hR : near M F u ⊆ R) :
    deg ((M ∪ F) \ R) u ≤ 1 := by
  refine le_trans (card_le_card fun e he => ?_) (hM u)
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  obtain ⟨h3, h4⟩ := mem_sdiff.1 h1
  rcases mem_union.1 h3 with h5 | h5
  · exact mem_filter.2 ⟨h5, h2⟩
  · exact absurd (hR (mem_near.2 ⟨h5, u, h2, Or.inl rfl⟩)) h4

/-- The prescriptions alone do not connect two positions that are not paired. -/
lemma not_reach_M (hM : ∀ v, deg M v ≤ 1) {u v : V n} (huv : u ≠ v) (he : s(u, v) ∉ M) :
    ¬ Reach ((M ∪ F) \ F) u v := fun h => by
  have h1 : ∀ e ∈ (M ∪ F) \ F, e ∈ M := fun e he => by
    obtain ⟨h2, h3⟩ := mem_sdiff.1 he
    exact (mem_union.1 h2).resolve_right h3
  rcases reach_marked hM (fun e he _ => h1 e he) (fun w _ e he _ => h1 e he) h with h2 | h2
  · exact huv h2.symm
  · exact he h2

end Combined.Proofs.Pl
