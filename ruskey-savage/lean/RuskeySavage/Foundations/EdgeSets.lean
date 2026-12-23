module

public import RuskeySavage.Foundations.Definitions
public import RuskeySavage.Foundations.Hypercube
public import RuskeySavage.Foundations.HypercubeEdges

@[expose] public section

/-!
# Degrees, components and coordinate flips
-/

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

section Generic

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma deg_le_of_subset {F G : Finset (Sym2 α)} (h : F ⊆ G) (v : α) : deg F v ≤ deg G v :=
  card_le_card (filter_subset_filter _ h)

lemma deg_union_of_disjoint {F G : Finset (Sym2 α)} (h : Disjoint F G) (v : α) :
    deg (F ∪ G) v = deg F v + deg G v := by
  unfold deg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

lemma deg_pos_iff {F : Finset (Sym2 α)} {v : α} : 0 < deg F v ↔ ∃ e ∈ F, v ∈ e := by
  unfold deg
  rw [card_pos]
  constructor
  · rintro ⟨e, he⟩
    rw [mem_filter] at he
    exact ⟨e, he.1, he.2⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e, mem_filter.2 ⟨he, hv⟩⟩

lemma deg_eq_zero_iff {F : Finset (Sym2 α)} {v : α} : deg F v = 0 ↔ ∀ e ∈ F, v ∉ e := by
  unfold deg
  rw [card_eq_zero, filter_eq_empty_iff]

lemma eq_of_deg_le_one {F : Finset (Sym2 α)} {v : α} (h : deg F v ≤ 1) {e e' : Sym2 α}
    (he : e ∈ F) (he' : e' ∈ F) (hv : v ∈ e) (hv' : v ∈ e') : e = e' :=
  card_le_one.1 h e (mem_filter.2 ⟨he, hv⟩) e' (mem_filter.2 ⟨he', hv'⟩)

lemma deg_insert {F : Finset (Sym2 α)} {e : Sym2 α} (he : e ∉ F) (u : α) :
    deg (insert e F) u = deg F u + if u ∈ e then 1 else 0 := by
  unfold deg
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun h' => he (mem_filter.1 h').1)]
  · simp

lemma deg_filter_le (S : Finset (Sym2 α)) (p : Sym2 α → Prop) [DecidablePred p] (v : α) :
    deg (S.filter p) v ≤ deg S v :=
  deg_le_of_subset (filter_subset _ _) v

lemma deg_filter_eq (S : Finset (Sym2 α)) (p : Sym2 α → Prop) [DecidablePred p] (v : α)
    (h : ∀ e ∈ S, v ∈ e → p e) : deg (S.filter p) v = deg S v := by
  unfold deg
  congr 1
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h e h1 h3⟩, h3⟩

lemma IsAcyc.mono {F G : Finset (Sym2 α)} (hG : IsAcyc G) (h : F ⊆ G) : IsAcyc F :=
  fun S hS hne => hG S (hS.trans h) hne

lemma IsLoopless.mono {F G : Finset (Sym2 α)} (hG : IsLoopless G) (h : F ⊆ G) : IsLoopless F :=
  fun e he => hG e (h he)

lemma exists_mem_sym2 (e : Sym2 α) : ∃ v, v ∈ e := by
  induction e using Sym2.ind with
  | h a b => exact ⟨a, Sym2.mem_mk_left a b⟩

lemma two_leaves {F : Finset (Sym2 α)} (hl : IsLoopless F) (hF : IsAcyc F) :
    ∀ S ⊆ F, S.Nonempty → ∃ v1 v2, v1 ≠ v2 ∧ deg S v1 = 1 ∧ deg S v2 = 1 := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS hne
    obtain ⟨v, hv⟩ := hF S hS hne
    obtain ⟨e, he⟩ := card_eq_one.1 hv
    have hmem : e ∈ S.filter (fun e => v ∈ e) := by
      rw [he]
      exact mem_singleton_self e
    have heS : e ∈ S := (mem_filter.1 hmem).1
    have hve : v ∈ e := (mem_filter.1 hmem).2
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    have hvw : v ≠ w := fun h => hl _ (hS heS) (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    have hSe : S = insert s(v, w) (S.erase s(v, w)) := (insert_erase heS).symm
    have hdeg : ∀ u, deg S u = deg (S.erase s(v, w)) u + if u ∈ s(v, w) then 1 else 0 := by
      intro u
      conv_lhs => rw [hSe]
      exact deg_insert (notMem_erase _ _) u
    have hv0 : deg (S.erase s(v, w)) v = 0 := by
      have := hdeg v
      rw [if_pos (Sym2.mem_mk_left v w), hv] at this
      omega
    rcases (S.erase s(v, w)).eq_empty_or_nonempty with h0 | h0
    · refine ⟨v, w, hvw, hv, ?_⟩
      rw [hdeg w, h0, if_pos (Sym2.mem_mk_right v w)]
      simp [deg]
    · obtain ⟨x1, x2, hx12, hx1, hx2⟩ :=
        ih _ (erase_ssubset heS) ((erase_subset _ _).trans hS) h0
      have hx1v : x1 ≠ v := fun h => by rw [h, hv0] at hx1; exact absurd hx1 (by norm_num)
      have hx2v : x2 ≠ v := fun h => by rw [h, hv0] at hx2; exact absurd hx2 (by norm_num)
      by_cases h1 : x1 = w
      · refine ⟨v, x2, fun h => hx2v h.symm, hv, ?_⟩
        rw [hdeg x2, hx2, if_neg]
        rw [Sym2.mem_iff]
        rintro (h | h)
        · exact hx2v h
        · exact hx12 (h1.trans h.symm)
      · by_cases h2 : x2 = w
        · refine ⟨x1, v, hx1v, ?_, hv⟩
          rw [hdeg x1, hx1, if_neg]
          rw [Sym2.mem_iff]
          rintro (h | h)
          · exact hx1v h
          · exact h1 h
        · refine ⟨x1, x2, hx12, ?_, ?_⟩
          · rw [hdeg x1, hx1, if_neg]
            rw [Sym2.mem_iff]
            rintro (h | h)
            · exact hx1v h
            · exact h1 h
          · rw [hdeg x2, hx2, if_neg]
            rw [Sym2.mem_iff]
            rintro (h | h)
            · exact hx2v h
            · exact h2 h

lemma reach_of_mem {F : Finset (Sym2 α)} (hl : IsLoopless F) {e : Sym2 α} (he : e ∈ F)
    {u w : α} (hu : u ∈ e) (hw : w ∈ e) : Reach F u w := by
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hu
  rcases Sym2.mem_iff.1 hw with rfl | rfl
  · exact Reachable.refl _
  · have hne : u ≠ w := fun h => hl _ he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    exact ((SimpleGraph.fromEdgeSet_adj _).2 ⟨by exact_mod_cast he, hne⟩).reachable

lemma Reach.symm' {F : Finset (Sym2 α)} {u w : α} (h : Reach F u w) : Reach F w u :=
  Reachable.symm h

lemma Reach.trans' {F : Finset (Sym2 α)} {u v w : α} (h : Reach F u v) (h' : Reach F v w) :
    Reach F u w :=
  Reachable.trans h h'

/-- Every matching is contained in a maximal one. -/
lemma exists_maximal_matching (G : SimpleGraph α) {M : Finset (Sym2 α)} (hM : IsMatchingOf G M) :
    ∃ M', M ⊆ M' ∧ IsMaximalMatchingOf G M' := by
  classical
  let A : Finset (Finset (Sym2 α)) := univ.filter (fun M' => M ⊆ M' ∧ IsMatchingOf G M')
  have hA : A.Nonempty := ⟨M, mem_filter.2 ⟨mem_univ _, subset_refl _, hM⟩⟩
  obtain ⟨M', hM'⟩ := A.exists_maximal hA
  have hmem := mem_filter.1 hM'.1
  refine ⟨M', hmem.2.1, hmem.2.2, fun e he heM h => ?_⟩
  have hin : insert e M' ∈ A := mem_filter.2 ⟨mem_univ _, hmem.2.1.trans (subset_insert _ _), h⟩
  have := hM'.2 hin (subset_insert _ _)
  exact heM (this (mem_insert_self e M'))

lemma not_isDiag_of_edge {G : SimpleGraph α} {e : Sym2 α} (he : e ∈ G.edgeSet) : ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet he

end Generic

end RuskeySavage

namespace RuskeySavage

open Finset SimpleGraph

section CubeLemmas

variable {n : ℕ}

@[simp] lemma flip_flip (j : Fin n) (v : V n) : flip j (flip j v) = v := by
  unfold flip
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma flip_apply_self (j : Fin n) (v : V n) : flip j v j = !v j := by
  simp [flip]

lemma flip_apply_ne {j i : Fin n} (h : i ≠ j) (v : V n) : flip j v i = v i := by
  simp [flip, Function.update_of_ne h]

lemma adj_flip (j : Fin n) (v : V n) : (Q n).Adj v (flip j v) :=
  (Gray3.Q_adj_iff v (flip j v)).2 ⟨j, rfl⟩

lemma adj_iff_flip {v w : V n} : (Q n).Adj v w ↔ ∃ j, w = flip j v :=
  Gray3.Q_adj_iff v w

lemma flip_ne (j : Fin n) (v : V n) : flip j v ≠ v := fun h =>
  (Q n).irrefl (h ▸ adj_flip j v)

lemma flip_inj_left {j j' : Fin n} {v : V n} (h : flip j v = flip j' v) : j = j' := by
  by_contra hne
  have := congrFun h j
  rw [flip_apply_self, flip_apply_ne hne] at this
  cases hv : v j <;> simp_all

lemma edge_flip_mem (j : Fin n) (v : V n) : s(v, flip j v) ∈ (Q n).edgeSet :=
  adj_flip j v

lemma card_filter_mem_sym2_le {α : Type*} [Fintype α] [DecidableEq α] (e : Sym2 α) :
    (univ.filter (fun v => v ∈ e)).card ≤ 2 := by
  induction e using Sym2.ind with
  | h a b =>
    calc (univ.filter (fun v => v ∈ s(a, b))).card ≤ ({a, b} : Finset α).card := by
          apply card_le_card
          intro v hv
          rw [mem_filter, Sym2.mem_iff] at hv
          rcases hv.2 with rfl | rfl <;> simp
      _ ≤ 2 := card_le_two

end CubeLemmas

end RuskeySavage
