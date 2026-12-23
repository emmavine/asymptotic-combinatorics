module

public import Tours.CycleList

/-!
# From a partial `2`-factor to disjoint paths

A family of paths with edges in `M`, covering all the vertices, with the least number of
members. The edges of `M` which it does not use close its members into cycles.
-/

@[expose] public section

open Finset

namespace Tours

variable {n : ℕ}

/-- A family of disjoint paths covering the vertices, with all its edges in `M`. -/
structure PathFam (M : Finset (Sym2 (Fin n))) (C : List (List (Fin n))) : Prop where
  cov : Cov C
  edge : ∀ c ∈ C, ∀ q ∈ prs c, s(q.1, q.2) ∈ M

/-- The path `c` is closed by an edge of `M`. -/
def IsClosed (M : Finset (Sym2 (Fin n))) (c : List (Fin n)) : Prop :=
  3 ≤ c.length ∧ ∃ a b, c.head? = some a ∧ c.getLast? = some b ∧ s(b, a) ∈ M

lemma prs_length {V : Type*} : ∀ l : List V, (prs l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have := prs_length (b :: l)
    simp only [prs, List.length_cons] at this ⊢; omega

lemma prs_split {V : Type*} {p q : V} : ∀ {l : List V}, (p, q) ∈ prs l →
    ∃ A B, l = A ++ p :: q :: B
  | [], h => by simp [prs] at h
  | [_], h => by simp [prs] at h
  | a :: b :: l, h => by
    simp only [prs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨[], l, rfl⟩
    · obtain ⟨A, B, hAB⟩ := prs_split h
      exact ⟨a :: A, B, by rw [hAB]; rfl⟩

/-- The arcs of a family of paths. -/
def arcs (C : List (List (Fin n))) : List (Fin n × Fin n) := (C.map prs).flatten

lemma mem_arcs {C : List (List (Fin n))} {q : Fin n × Fin n} :
    q ∈ arcs C ↔ ∃ c ∈ C, q ∈ prs c := by
  unfold arcs; simp

lemma arcs_length (C : List (List (Fin n))) (hC : ∀ c ∈ C, c ≠ []) :
    (arcs C).length + C.length = C.flatten.length := by
  induction C with
  | nil => simp [arcs]
  | cons c C ih =>
    have h1 := ih fun c' h => hC c' (List.mem_cons_of_mem _ h)
    have h2 := prs_length c
    have h3 : 0 < c.length := List.length_pos_iff.2 (hC c (by simp))
    simp only [arcs, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at h1 ⊢
    omega

lemma Cov.flatten_length {C : List (List (Fin n))} (hC : Cov C) : C.flatten.length = n := by
  have h1 : C.flatten.toFinset = univ := eq_univ_iff_forall.2 fun v => List.mem_toFinset.2 (hC.cover v)
  rw [← List.toFinset_card_of_nodup hC.nodup, h1, card_univ, Fintype.card_fin]

/-- **Few paths**: their number is the number of missing edges plus the number of closed paths. -/
theorem exists_paths {M : Finset (Sym2 (Fin n))} (hM : ∀ e ∈ M, ¬ e.IsDiag)
    (hdeg : ∀ v, #{e ∈ M | v ∈ e} ≤ 2) [DecidablePred (IsClosed M)] :
    ∃ C, PathFam M C ∧ #M + C.length ≤ n + (C.filter fun c => IsClosed M c).length := by
  classical
  -- a family with the least number of members
  have hex : ∃ k, ∃ C, PathFam M C ∧ C.length = k := by
    refine ⟨_, (List.finRange n).map fun v => [v], ⟨⟨by simp, ?_, ?_⟩, ?_⟩, rfl⟩
    · have : ((List.finRange n).map fun v => [v]).flatten = List.finRange n := by
        induction List.finRange n with
        | nil => rfl
        | cons a l ih => simp [ih]
      rw [this]; exact List.nodup_finRange n
    · intro v; simp
    · intro c hc q hq
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
      simp [prs] at hq
  obtain ⟨C, hC, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ C', PathFam M C' → C.length ≤ C'.length := fun C' hC' => by
    rw [hlen]; exact Nat.find_min' hex ⟨C', hC', rfl⟩
  refine ⟨C, hC, ?_⟩
  set U : Finset (Sym2 (Fin n)) := ((arcs C).map fun q => s(q.1, q.2)).toFinset with hU
  have hUc : #U ≤ (arcs C).length := (List.toFinset_card_le _).trans (by simp)
  have hmemU : ∀ p q, (p, q) ∈ arcs C → s(p, q) ∈ U := fun p q h => by
    rw [hU, List.mem_toFinset]; exact List.mem_map.2 ⟨(p, q), h, rfl⟩
  have hnd := hC.cov.nodup
  have hcnd : ∀ c ∈ C, c.Nodup := fun c hc => (List.nodup_flatten.1 hnd).1 c hc
  -- a vertex on an unused edge is an end of its path
  have hend : ∀ x y, s(x, y) ∈ M → s(x, y) ∉ U → ∀ c ∈ C, x ∈ c →
      c.head? = some x ∨ c.getLast? = some x := by
    intro x y hxy hnU c hc hx
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
    rcases List.eq_nil_or_concat A with rfl | ⟨A', a, rfl⟩
    · simp at hcon
    cases B with
    | nil => simp at hcon
    | cons b B =>
      have hax : (a, x) ∈ arcs C := mem_arcs.2 ⟨_, hc, by
        rw [List.concat_eq_append, List.append_assoc, List.singleton_append, prs_append]
        simp [prs]⟩
      have hxb : (x, b) ∈ arcs C := mem_arcs.2 ⟨_, hc, by rw [prs_append]; simp [prs]⟩
      have hab : a ≠ b := by
        have h1 := hcnd _ hc
        have := (List.nodup_append.1 h1).2.2 a (by simp) b (by simp)
        exact this
      have hne1 : s(a, x) ≠ s(x, b) := fun h => by
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact hab (h1.trans h2)
        · exact hab h1
      have hne2 : s(x, y) ≠ s(a, x) := fun h => hnU (h ▸ hmemU _ _ hax)
      have hne3 : s(x, y) ≠ s(x, b) := fun h => hnU (h ▸ hmemU _ _ hxb)
      have hsub : ({s(x, y), s(a, x), s(x, b)} : Finset (Sym2 (Fin n))) ⊆ {e ∈ M | x ∈ e} := by
        intro e he
        simp only [mem_insert, mem_singleton] at he
        obtain ⟨c1, hc1, h1⟩ := mem_arcs.1 hax
        obtain ⟨c2, hc2, h2⟩ := mem_arcs.1 hxb
        rcases he with rfl | rfl | rfl
        · exact mem_filter.2 ⟨hxy, by simp⟩
        · exact mem_filter.2 ⟨hC.edge _ hc1 _ h1, by simp⟩
        · exact mem_filter.2 ⟨hC.edge _ hc2 _ h2, by simp⟩
      have h3 := (card_le_card hsub).trans (hdeg x)
      rw [card_insert_of_notMem (by simp [hne2, hne3]), card_insert_of_notMem (by simp [hne1]),
        card_singleton] at h3
      omega
  -- both ends of an unused edge are on the same path
  have hsame : ∀ x y, s(x, y) ∈ M → s(x, y) ∉ U → ∀ c ∈ C, x ∈ c → y ∈ c := by
    intro x y hxy hnU c hc hx
    by_contra hy
    obtain ⟨c', hc', hyc'⟩ := List.mem_flatten.1 (hC.cov.cover y)
    have hcc : c ≠ c' := fun h => hy (h ▸ hyc')
    -- orient the two paths
    have key1 : ∃ D, (D.Perm c ∧ ∀ q ∈ prs D, s(q.1, q.2) ∈ M) ∧ D.getLast? = some x := by
      rcases hend x y hxy hnU c hc hx with h | h
      · refine ⟨c.reverse, ⟨List.reverse_perm _, ?_⟩, by rw [List.getLast?_reverse, h]⟩
        rintro ⟨p, q⟩ hq
        rw [mem_prs_reverse] at hq
        rw [Sym2.eq_swap]; exact hC.edge c hc _ hq
      · exact ⟨c, ⟨List.Perm.refl _, hC.edge c hc⟩, h⟩
    have hyx : s(y, x) ∈ M := by rw [Sym2.eq_swap]; exact hxy
    have hyxU : s(y, x) ∉ U := by rw [Sym2.eq_swap]; exact hnU
    have key2 : ∃ D, (D.Perm c' ∧ ∀ q ∈ prs D, s(q.1, q.2) ∈ M) ∧ D.head? = some y := by
      rcases hend y x hyx hyxU c' hc' hyc' with h | h
      · exact ⟨c', ⟨List.Perm.refl _, hC.edge c' hc'⟩, h⟩
      · refine ⟨c'.reverse, ⟨List.reverse_perm _, ?_⟩, by rw [List.head?_reverse, h]⟩
        rintro ⟨p, q⟩ hq
        rw [mem_prs_reverse] at hq
        rw [Sym2.eq_swap]; exact hC.edge c' hc' _ hq
    obtain ⟨D, ⟨hD1, hD2⟩, hD3⟩ := key1
    obtain ⟨D', ⟨hD1', hD2'⟩, hD3'⟩ := key2
    -- remove the two paths and add their union
    have hp1 : C.Perm (c :: C.erase c) := List.perm_cons_erase hc
    have hc'2 : c' ∈ C.erase c := (List.mem_erase_of_ne (Ne.symm hcc)).2 hc'
    have hp2 : (C.erase c).Perm (c' :: (C.erase c).erase c') := List.perm_cons_erase hc'2
    set R := (C.erase c).erase c' with hR
    have hp : C.Perm (c :: c' :: R) := hp1.trans (List.Perm.cons _ hp2)
    have hflat : ((D ++ D') :: R).flatten.Perm C.flatten := by
      refine List.Perm.trans ?_ (List.Perm.flatten hp).symm
      simp only [List.flatten_cons, List.append_assoc]
      exact List.Perm.append hD1 (List.Perm.append_right _ hD1')
    have hnew : PathFam M ((D ++ D') :: R) := by
      refine ⟨⟨?_, hflat.nodup_iff.2 hnd, fun v => hflat.mem_iff.2 (hC.cov.cover v)⟩, ?_⟩
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · intro h; rw [List.append_eq_nil_iff] at h; rw [h.1] at hD3; simp at hD3
        · exact hC.cov.ne d (List.mem_of_mem_erase (List.mem_of_mem_erase hd))
      · intro d hd q hq
        rcases List.mem_cons.1 hd with rfl | hd
        · obtain ⟨E, rfl⟩ := List.getLast?_eq_some_iff.1 hD3
          obtain ⟨t, rfl⟩ : ∃ t, D' = y :: t := by
            cases D' with
            | nil => simp at hD3'
            | cons a t => simp at hD3'; exact ⟨t, by rw [hD3']⟩
          rw [List.append_assoc, List.singleton_append, prs_append, List.mem_append] at hq
          rcases hq with hq | hq
          · exact hD2 q hq
          · simp only [prs, List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact hxy
            · exact hD2' q hq
        · exact hC.edge d (List.mem_of_mem_erase (List.mem_of_mem_erase hd)) q hq
    have h1 := hmin _ hnew
    have h2 := hp.length_eq
    simp only [List.length_cons] at h1 h2; omega
  -- unused edges correspond to closed paths
  have hclosed : #(M \ U) ≤ (C.filter fun c => IsClosed M c).length := by
    have hCnd : C.Nodup := by
      refine List.nodup_iff_count_le_one.2 fun c => ?_
      by_contra hcount
      rw [not_le] at hcount
      have hcC : c ∈ C := List.count_pos_iff.1 (by omega)
      obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (hC.cov.ne c hcC)
      have hp1 := List.perm_cons_erase hcC
      have h2 : (a :: l) ∈ C.erase (a :: l) := List.count_pos_iff.1 (by
        rw [List.count_erase_self]; omega)
      have h3 := (List.Perm.flatten hp1).nodup_iff.1 hnd
      rw [List.flatten_cons, List.nodup_append] at h3
      exact h3.2.2 a (by simp) a (List.mem_flatten.2 ⟨_, h2, by simp⟩) rfl
    rw [← List.toFinset_card_of_nodup (hCnd.filter _)]
    -- the edge of a closed path
    let g : List (Fin n) → Option (Sym2 (Fin n)) := fun c =>
      match c.head?, c.getLast? with
      | some a, some b => some s(b, a)
      | _, _ => none
    have hsub : ((M \ U).image some) ⊆ ((C.filter fun c => IsClosed M c).toFinset).image g := by
      intro o ho
      obtain ⟨e, he, rfl⟩ := mem_image.1 ho
      obtain ⟨heM, heU⟩ := mem_sdiff.1 he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := by have := hM _ heM; simpa using this
        obtain ⟨c, hc, hx⟩ := List.mem_flatten.1 (hC.cov.cover x)
        have hy := hsame x y heM heU c hc hx
        have heM' : s(y, x) ∈ M := by rw [Sym2.eq_swap]; exact heM
        have heU' : s(y, x) ∉ U := by rw [Sym2.eq_swap]; exact heU
        have main : ∀ x y : Fin n, x ≠ y → s(x, y) ∈ M → s(x, y) ∉ U → c.head? = some x →
            c.getLast? = some y → IsClosed M c := by
          intro x y hxy hM' hU' h1 h2
          refine ⟨?_, x, y, h1, h2, by rw [Sym2.eq_swap]; exact hM'⟩
          rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨b', t⟩⟩⟩
          · simp at h1
          · simp at h1 h2; exact absurd (h1.symm.trans h2) hxy
          · simp at h1 h2
            subst h1 h2
            exact absurd (hmemU _ _ (mem_arcs.2 ⟨_, hc, by simp [prs]⟩)) hU'
          · simp
        rcases hend x y heM heU c hc hx with h1 | h1 <;>
          rcases hend y x heM' heU' c hc hy with h2 | h2
        · rw [h1] at h2; exact absurd (Option.some.inj h2) hxy
        · refine mem_image.2 ⟨c, ?_, by simp only [g, h1, h2]; rw [Sym2.eq_swap]⟩
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨hc, by simpa using main x y hxy heM heU h1 h2⟩
        · refine mem_image.2 ⟨c, ?_, by simp only [g, h1, h2]⟩
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨hc, by simpa using main y x hxy.symm heM' heU' h2 h1⟩
        · rw [h1] at h2; exact absurd (Option.some.inj h2) hxy
    have h1 := (card_le_card hsub).trans card_image_le
    rwa [card_image_of_injective _ (Option.some_injective _)] at h1
  have h1 := arcs_length C hC.cov.ne
  rw [hC.cov.flatten_length] at h1
  have h2 : #M ≤ #(M \ U) + #U := by
    have := card_le_card (show M ⊆ (M \ U) ∪ U by intro e he; by_cases h : e ∈ U <;> simp [he, h])
    exact this.trans (card_union_le _ _)
  omega

/-! ## The partial permutation -/

lemma idx_succ {C : List (List (Fin n))} (hnd : C.flatten.Nodup) {q : Fin n × Fin n}
    (hq : q ∈ arcs C) : C.flatten.idxOf q.2 = C.flatten.idxOf q.1 + 1 := by
  obtain ⟨c, hc, hq'⟩ := mem_arcs.1 hq
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem hc
  obtain ⟨A, B, rfl⟩ := prs_split (p := q.1) (q := q.2) hq'
  have he : (X ++ (A ++ q.1 :: q.2 :: B) :: Y).flatten
      = (X.flatten ++ A) ++ q.1 :: q.2 :: (B ++ Y.flatten) := by simp
  rw [he] at hnd ⊢
  set A' := X.flatten ++ A
  have h1 : q.1 ∉ A' := fun h => (List.nodup_append.1 hnd).2.2 _ h _ (by simp) rfl
  have h2 : q.2 ∉ A' := fun h => (List.nodup_append.1 hnd).2.2 _ h _ (by simp) rfl
  have h3 : q.1 ≠ q.2 := fun h =>
    (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 (by rw [h]; simp)
  rw [List.idxOf_append_of_notMem h1, List.idxOf_append_of_notMem h2, List.idxOf_cons_self,
    List.idxOf_cons_ne _ h3, List.idxOf_cons_self]

/-- The partial permutation given by a family of paths: every arc `u → Q u`, `u ∉ F`, is an arc
of the family. -/
theorem exists_perm {C : List (List (Fin n))} (hC : Cov C) : ∃ (Q : Equiv.Perm (Fin n))
    (F : Finset (Fin n)), #F ≤ C.length ∧ (∀ u, u ∉ F → (u, Q u) ∈ arcs C) ∧
      ∀ u, u ∉ F → C.flatten.idxOf u < C.flatten.idxOf (Q u) := by
  classical
  have hnd := hC.nodup
  -- the arcs are determined by either end
  have hinj2 : ∀ q ∈ arcs C, ∀ q' ∈ arcs C, q.2 = q'.2 → q = q' := by
    intro q hq q' hq' h
    refine Prod.ext ?_ h
    have h1 := idx_succ hnd hq; have h2 := idx_succ hnd hq'
    rw [h, h2] at h1
    exact (List.idxOf_inj (hC.cover _)).1 (by omega)
  set F : Finset (Fin n) := (C.filterMap List.getLast?).toFinset with hF
  have hnext : ∀ u, u ∉ F → ∃ v, (u, v) ∈ arcs C := by
    intro u hu
    obtain ⟨c, hc, huc⟩ := List.mem_flatten.1 (hC.cover u)
    obtain ⟨x, hx⟩ : ∃ x, c.getLast? = some x := Option.isSome_iff_exists.1 (by
      rw [List.getLast?_isSome]; exact hC.ne c hc)
    have hne : u ≠ x := by
      rintro rfl
      exact hu (by rw [hF, List.mem_toFinset]; exact List.mem_filterMap.2 ⟨c, hc, hx⟩)
    obtain ⟨A, z, B, rfl, -⟩ := split_of_mem huc hx hne
    exact ⟨z, mem_arcs.2 ⟨_, hc, by rw [prs_append]; simp [prs]⟩⟩
  choose! f hf using hnext
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin n) (t := (univ : Finset (Fin n)))
    (by simp) (s := Fᶜ) (f := f) (subset_univ _) (by
      intro u hu v hv h
      have h1 := hf u (by simpa using hu)
      have h2 := hf v (by simpa using hv)
      exact congrArg Prod.fst (hinj2 _ h1 _ h2 h))
  set Q : Equiv.Perm (Fin n) := g.trans (Equiv.subtypeUnivEquiv fun x => mem_univ x) with hQ
  have hQf : ∀ u, u ∉ F → Q u = f u := fun u hu => hg u (mem_compl.2 hu)
  have harc : ∀ u, u ∉ F → (u, Q u) ∈ arcs C := fun u hu => by rw [hQf u hu]; exact hf u hu
  refine ⟨Q, F, ?_, harc, fun u hu => ?_⟩
  · exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
  · have := idx_succ hnd (harc u hu)
    simp only at this; omega

/-- The arcs of the family use distinct edges of `M`. -/
lemma retained_cost {M : Finset (Sym2 (Fin n))} {C : List (List (Fin n))} (hC : PathFam M C)
    {Q : Equiv.Perm (Fin n)} {F : Finset (Fin n)} (hQ : ∀ u, u ∉ F → (u, Q u) ∈ arcs C)
    {w : Sym2 (Fin n) → ℝ} (hw : ∀ e, 0 ≤ w e) (S : Finset (Fin n)) (hS : ∀ u ∈ S, u ∉ F) :
    ∑ u ∈ S, w s(u, Q u) ≤ ∑ e ∈ M, w e := by
  classical
  have hinj : Set.InjOn (fun u => s(u, Q u)) S := by
    intro u hu v hv h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · have h3 := idx_succ hC.cov.nodup (hQ u (hS u hu))
      have h4 := idx_succ hC.cov.nodup (hQ v (hS v hv))
      simp only at h3 h4
      rw [h2] at h3; rw [← h1] at h4; omega
  rw [← sum_image (f := w) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => hw e
  intro e he
  obtain ⟨u, hu, rfl⟩ := mem_image.1 he
  obtain ⟨c, hc, hq⟩ := mem_arcs.1 (hQ u (hS u hu))
  exact hC.edge c hc _ hq

end Tours
