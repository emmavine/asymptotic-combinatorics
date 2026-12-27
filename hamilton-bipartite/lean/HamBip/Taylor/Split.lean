module

public import HamBip.Count.Forest

/-!
# Linear forests on disjoint sets of rows and columns
-/

@[expose] public section

namespace HamBip.Split

open Finset Equiv SimpleGraph HamBip.Count
open HamiltonDecompositions (PInj Closed acArcs mem_acArcs)
open LatinSeq.ZeroFree (lft rgt side_cases lft_ne_rgt lft_inj rgt_inj)
open HamBip.Zero
open scoped Classical

noncomputable section

variable {n : ℕ} {A B S : Finset (Fin n × Fin n)}

/-- No common column and no common row. -/
def Apart2 (A B : Finset (Fin n × Fin n)) : Prop := ∀ e ∈ A, ∀ f ∈ B, e.1 ≠ f.1 ∧ e.2 ≠ f.2

theorem Apart2.symm (h : Apart2 A B) : Apart2 B A := fun e he f hf => ⟨(h f hf e he).1.symm, (h f hf e he).2.symm⟩

theorem gS_mono {A B : Finset (Fin n × Fin n)} (h : A ⊆ B) : gS A ≤ gS B := by
  intro a b q
  rcases a with a | a <;> rcases b with b | b
  · exact absurd q gS_ll
  · exact gS_lr.2 (h (gS_lr.1 q))
  · exact (gS_lr.2 (h (gS_lr.1 q.symm))).symm
  · exact absurd q gS_rr

/-- The vertex is an end of an edge of `A`. -/
def Inc (A : Finset (Fin n × Fin n)) (x : Fin n ⊕ Fin n) : Prop := ∃ e ∈ A, x = .inl e.1 ∨ x = .inr e.2

theorem step (h : Apart2 A B) {x y : Fin n ⊕ Fin n} (hx : Inc A x) (q : (gS (A ∪ B)).Adj x y) :
    (gS A).Adj x y ∧ Inc A y := by
  obtain ⟨e, he, hx⟩ := hx
  have key : ∀ c s, (c, s) ∈ A ∪ B → (c = e.1 ∨ s = e.2) → (c, s) ∈ A := by
    intro c s m q
    rcases mem_union.1 m with m | m
    · exact m
    · rcases q with q | q
      · exact absurd q.symm (h e he _ m).1
      · exact absurd q.symm (h e he _ m).2
  rcases x with x | x <;> rcases y with y | y
  · exact absurd q gS_ll
  · have m : (x, y) ∈ A := key x y (gS_lr.1 q) (.inl (by
      rcases hx with hx | hx
      exacts [Sum.inl.inj hx, absurd hx Sum.inl_ne_inr]))
    exact ⟨gS_lr.2 m, _, m, .inr rfl⟩
  · have m : (y, x) ∈ A := key y x (gS_lr.1 q.symm) (.inr (by
      rcases hx with hx | hx
      exacts [absurd hx Sum.inr_ne_inl, Sum.inr.inj hx]))
    exact ⟨(gS_lr.2 m).symm, _, m, .inl rfl⟩
  · exact absurd q gS_rr

theorem walk (h : Apart2 A B) : ∀ {x y : Fin n ⊕ Fin n} (w : (gS (A ∪ B)).Walk x y), Inc A x →
    (∀ d ∈ w.edges, d ∈ (gS A).edgeSet) ∧ (gS A).Reachable x y := by
  intro x y w
  induction w with
  | nil => exact fun _ => ⟨by simp, Reachable.refl _⟩
  | cons q w ih =>
    intro hx
    obtain ⟨q', hy⟩ := step h hx q
    obtain ⟨a, b⟩ := ih hy
    refine ⟨fun d hd => ?_, q'.reachable.trans b⟩
    rw [Walk.edges_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    exacts [q', a d hd]

theorem reach_iff (h : Apart2 A B) {x y : Fin n ⊕ Fin n} (hx : Inc A x) :
    (gS (A ∪ B)).Reachable x y ↔ (gS A).Reachable x y :=
  ⟨fun ⟨w⟩ => (walk h w hx).2, fun r => r.mono (gS_mono subset_union_left)⟩

theorem acyclic_union (h : Apart2 A B) (a : (gS A).IsAcyclic) (b : (gS B).IsAcyclic) : (gS (A ∪ B)).IsAcyclic := by
  intro v c hc
  have inc : Inc (A ∪ B) v := by
    cases c with
    | nil => exact absurd hc Walk.not_isCycle_nil
    | @cons _ w _ q c =>
      rcases v with v | v <;> rcases w with w | w
      · exact absurd q gS_ll
      · exact ⟨_, gS_lr.1 q, .inl rfl⟩
      · exact ⟨_, gS_lr.1 q.symm, .inr rfl⟩
      · exact absurd q gS_rr
  obtain ⟨e, he, hv⟩ := inc
  rcases mem_union.1 he with he | he
  · have t := (walk h c ⟨e, he, hv⟩).1
    exact a _ (hc.transfer t)
  · have h' : Apart2 B A := h.symm
    have e1 : gS (A ∪ B) = gS (B ∪ A) := by rw [union_comm]
    have t := (walk h' (c.mapLe e1.le) ⟨e, he, hv⟩).1
    exact b _ ((hc.mapLe e1.le).transfer t)

/-! ## The classes of edges -/

/-- The edges in the component of `e`. -/
def cls (S : Finset (Fin n × Fin n)) (e : Fin n × Fin n) : Finset (Fin n × Fin n) := part S (kap S e)

theorem mem_cls {e f : Fin n × Fin n} : f ∈ cls S e ↔ f ∈ S ∧ (gS S).Reachable (.inl f.1) (.inl e.1) := by
  unfold cls part kap
  rw [mem_filter, ConnectedComponent.eq]

theorem self_cls {e : Fin n × Fin n} (he : e ∈ S) : e ∈ cls S e := mem_cls.2 ⟨he, Reachable.refl _⟩

theorem cls_union (h : Apart2 A B) {e : Fin n × Fin n} (he : e ∈ A) : cls (A ∪ B) e = cls A e := by
  ext f
  rw [mem_cls, mem_cls]
  have i : Inc A (.inl e.1) := ⟨e, he, .inl rfl⟩
  constructor
  · rintro ⟨m, r⟩
    have r' := (reach_iff h i).1 r.symm
    refine ⟨?_, r'.symm⟩
    rcases mem_union.1 m with m | m
    · exact m
    have inc : Inc A (.inl f.1) := by
      have : ∀ {x y} (w : (gS (A ∪ B)).Walk x y), Inc A x → Inc A y := by
        intro x y w
        induction w with
        | nil => exact id
        | cons q _ ih => exact fun hx => ih (step h hx q).2
      obtain ⟨w⟩ := r.symm
      exact this w i
    obtain ⟨g, hg, q | q⟩ := inc
    · exact absurd (Sum.inl.inj q).symm (h g hg f m).1
    · exact absurd q Sum.inl_ne_inr
  · rintro ⟨m, r⟩
    exact ⟨mem_union_left _ m, r.mono (gS_mono subset_union_left)⟩

/-- The number of classes with a given property of the size. -/
def num (p : ℕ → Prop) (S : Finset (Fin n × Fin n)) : ℕ := ((S.image (cls S)).filter fun X => p X.card).card

theorem num_eq (p : ℕ → Prop) : num p S = ((comps S).filter fun C => p (part S C).card).card := by
  unfold num comps
  have e : S.image (cls S) = (S.image (kap S)).image (part S) := by rw [image_image]; rfl
  rw [e, filter_image, card_image_of_injOn]
  intro C hC D _ q
  obtain ⟨e, he, rfl⟩ := mem_image.1 (mem_filter.1 (mem_coe.1 hC)).1
  have m : e ∈ part S (kap S e) := mem_filter.2 ⟨he, rfl⟩
  rw [q] at m
  exact (mem_filter.1 m).2

theorem num_union (p : ℕ → Prop) (h : Apart2 A B) : num p (A ∪ B) = num p A + num p B := by
  have a : A.image (cls (A ∪ B)) = A.image (cls A) := image_congr fun e he => cls_union h (mem_coe.1 he)
  have b : B.image (cls (A ∪ B)) = B.image (cls B) := image_congr fun e he => by
    rw [union_comm]; exact cls_union h.symm (mem_coe.1 he)
  unfold num
  rw [image_union, a, b, filter_union, card_union_of_disjoint]
  refine disjoint_filter_filter (disjoint_left.2 fun X hX hY => ?_)
  obtain ⟨e, he, rfl⟩ := mem_image.1 hX
  obtain ⟨f, hf, q⟩ := mem_image.1 hY
  have m : e ∈ cls B f := q ▸ self_cls he
  exact (h e he e (mem_cls.1 m).1).1 rfl

theorem oddP_num : oddP S = num Odd S := by
  rw [num_eq, oddP_eq]; unfold Od; congr!

theorem evenP_num : evenP S = num (fun k => ¬Odd k) S := by
  rw [num_eq, evenP_eq]; unfold Ev; congr!

theorem oddP_union (h : Apart2 A B) : oddP (A ∪ B) = oddP A + oddP B := by
  rw [oddP_num, oddP_num, oddP_num, num_union _ h]

theorem evenP_union (h : Apart2 A B) : evenP (A ∪ B) = evenP A + evenP B := by
  rw [evenP_num, evenP_num, evenP_num, num_union _ h]

theorem paths_le : evenP S + oddP S ≤ S.card := by
  rw [evenP_num, oddP_num]
  unfold num
  rw [add_comm, card_filter_add_card_filter_not]
  exact card_image_le

theorem linF_sub (h : A ⊆ B) (l : LinF B) : LinF A :=
  ⟨fun c => (card_le_card (filter_subset_filter _ h)).trans (l.1 c),
    fun s => (card_le_card (filter_subset_filter _ h)).trans (l.2.1 s), l.2.2.anti (gS_mono h)⟩

theorem linF_union (h : Apart2 A B) : LinF (A ∪ B) ↔ LinF A ∧ LinF B := by
  refine ⟨fun l => ⟨linF_sub subset_union_left l, linF_sub subset_union_right l⟩, fun ⟨a, b⟩ => ⟨?_, ?_, ?_⟩⟩
  · intro c
    rw [filter_union]
    by_cases q : ∃ e ∈ A, e.1 = c
    · obtain ⟨e, he, rfl⟩ := q
      have : B.filter (fun f => f.1 = e.1) = ∅ := filter_false_of_mem fun f hf x => (h e he f hf).1 x.symm
      rw [this, union_empty]; exact a.1 _
    · have : A.filter (fun f => f.1 = c) = ∅ := filter_false_of_mem fun f hf x => q ⟨f, hf, x⟩
      rw [this, empty_union]; exact b.1 _
  · intro s
    rw [filter_union]
    by_cases q : ∃ e ∈ A, e.2 = s
    · obtain ⟨e, he, rfl⟩ := q
      have : B.filter (fun f => f.2 = e.2) = ∅ := filter_false_of_mem fun f hf x => (h e he f hf).2 x.symm
      rw [this, union_empty]; exact a.2.1 _
    · have : A.filter (fun f => f.2 = s) = ∅ := filter_false_of_mem fun f hf x => q ⟨f, hf, x⟩
      rw [this, empty_union]; exact b.2.1 _
  · exact acyclic_union h a.2.2 b.2.2

/-- `|S| + o` is even. -/
theorem even_paths (l : LinF S) : 2 * ((S.card + oddP S) / 2) = S.card + oddP S := by
  obtain ⟨T, hT, P⟩ := exists_proper S l
  have := two_T l P hT
  omega

/-- A set of edges which is in a Hamiltonian pair, and is smaller than `n`, is a linear forest. -/
theorem linF_of_cnt (n2 : 2 ≤ n) (small : S.card < n)
    (h : ((hp n).filter fun p => ∀ e ∈ S, edg p e.1 e.2).card ≠ 0) : LinF S := by
  have h' := h
  rw [sum_NhT n2] at h'
  obtain ⟨T, hT, nz⟩ := exists_ne_zero_of_sum_ne_zero h'
  have hT := mem_powerset.1 hT
  have P := proper_of_ne nz
  obtain ⟨p, hp'⟩ := card_ne_zero.1 h
  obtain ⟨-, con⟩ := mem_filter.1 hp'
  refine ⟨fun c => ?_, fun s => ?_, ?_⟩
  · have sub : S.filter (fun e => e.1 = c) ⊆ {(c, p.1 c), (c, p.2 c)} := by
      intro e he
      obtain ⟨m, rfl⟩ := mem_filter.1 he
      rw [mem_insert, mem_singleton]
      exact (con e m).imp (fun q => Prod.ext rfl q.symm) fun q => Prod.ext rfl q.symm
    exact (card_le_card sub).trans card_le_two
  · have sub : S.filter (fun e => e.2 = s) ⊆ {(p.1.symm s, s), (p.2.symm s, s)} := by
      intro e he
      obtain ⟨m, rfl⟩ := mem_filter.1 he
      rw [mem_insert, mem_singleton]
      exact (con e m).imp (fun q => Prod.ext (p.1.eq_symm_apply.2 q) rfl) fun q =>
        Prod.ext (p.2.eq_symm_apply.2 q) rfl
    exact (card_le_card sub).trans card_le_two
  have ac : arcE S T ∈ acArcs := by
    refine acyc_or nz P hT fun q => ?_
    have c := card_o1' P hT
    rw [q.1, card_empty] at c
    have := card_le_card hT
    omega
  intro v w hw
  set R : Finset (Fin (n + n)) := w.support.toFinset.image (phi n) with hR
  have z := (mem_acArcs.1 ac).2 R fun x hx => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    have hu := List.mem_toFinset.1 hu
    have two := hw.ncard_neighborSet_toSubgraph_eq_two hu
    obtain ⟨a, b, ab, e⟩ := Set.ncard_eq_two.1 two
    have nb : ∀ y ∈ ({a, b} : Set (Fin n ⊕ Fin n)), (gS S).Adj u y ∧ phi n y ∈ R := by
      intro y hy
      rw [← e] at hy
      have adj : w.toSubgraph.Adj u y := hy
      refine ⟨adj.adj_sub, mem_image_of_mem _ (List.mem_toFinset.2 ?_)⟩
      exact w.mem_verts_toSubgraph.1 (w.toSubgraph.edge_vert adj.symm)
    obtain ⟨a1, a2⟩ := nb a (Set.mem_insert _ _)
    obtain ⟨b1, b2⟩ := nb b (Set.mem_insert_of_mem _ rfl)
    have colour : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → e.1 = f.1 ∨ e.2 = f.2 → (e ∈ T ↔ f ∉ T) := P
    rcases u with c | s
    · rcases a with a | a
      · exact absurd a1 gS_ll
      rcases b with b | b
      · exact absurd b1 gS_ll
      have m1 := gS_lr.1 a1
      have m2 := gS_lr.1 b1
      have d := colour _ m1 _ m2 (fun q => ab (by rw [(Prod.mk.inj q).2])) (.inl rfl)
      by_cases t : (c, a) ∈ T
      · exact ⟨_, a2, by rw [phi_l, phi_r]; exact mem1.2 t⟩
      · exact ⟨_, b2, by rw [phi_l, phi_r]; exact mem1.2 (by tauto)⟩
    · rcases a with a | a
      swap
      · exact absurd a1 gS_rr
      rcases b with b | b
      swap
      · exact absurd b1 gS_rr
      have m1 := gS_lr.1 a1.symm
      have m2 := gS_lr.1 b1.symm
      have d := colour _ m1 _ m2 (fun q => ab (by rw [(Prod.mk.inj q).1])) (.inr rfl)
      by_cases t : (a, s) ∈ T
      · exact ⟨_, b2, by rw [phi_r, phi_l]; exact mem2.2 (mem_sdiff.2 ⟨m2, by tauto⟩)⟩
      · exact ⟨_, a2, by rw [phi_r, phi_l]; exact mem2.2 (mem_sdiff.2 ⟨m1, t⟩)⟩
  have : phi n v ∈ R := mem_image_of_mem _ (List.mem_toFinset.2 w.start_mem_support)
  rw [z] at this
  exact notMem_empty _ this

end

end HamBip.Split
