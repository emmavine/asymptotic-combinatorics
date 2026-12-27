module

public import HamBip.Count.Arcs

/-!
# `ForestCount`, lemma 3.1 (a)
-/

@[expose] public section

namespace HamBip.Count

open Finset Equiv SimpleGraph
open HamiltonDecompositions (PInj Closed acArcs mem_acArcs)
open LatinSeq.ZeroFree (lft rgt side_cases lft_ne_rgt lft_inj rgt_inj)
open HamBip.Zero
open scoped Classical

noncomputable section

variable {n : ℕ} {S T : Finset (Fin n × Fin n)}

theorem gS_lr {c s : Fin n} : (gS S).Adj (.inl c) (.inr s) ↔ (c, s) ∈ S := by
  simp only [gS, fromRel_adj, ne_eq, reduceCtorEq, not_false_eq_true, true_and, Sum.inl.injEq, Sum.inr.injEq,
    false_and, and_false, exists_false, or_false]
  exact ⟨fun ⟨e, he, a, b⟩ => by rw [a, b]; exact he, fun h => ⟨_, h, rfl, rfl⟩⟩

theorem gS_ll {c d : Fin n} : ¬(gS S).Adj (.inl c) (.inl d) := by simp [gS]

theorem gS_rr {c d : Fin n} : ¬(gS S).Adj (.inr c) (.inr d) := by simp [gS]

/-- A forest has no nonempty set of vertices in which every vertex has two neighbours. -/
theorem forest_min {V : Type*} [Finite V] (G : SimpleGraph V) (ac : G.IsAcyclic) (R : Set V)
    (two : ∀ v ∈ R, ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) : R = ∅ := by
  by_contra ne
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.2 ne
  have := Fintype.ofFinite V
  set H := G.induce R with hH
  have acH : H.IsAcyclic := ac.comap (Embedding.induce R).toHom Subtype.val_injective
  set K := H.connectedComponentMk ⟨v, hv⟩ with hK
  have acK : K.toSimpleGraph.IsAcyclic := acH.comap K.toSimpleGraph_hom Subtype.val_injective
  have tree : K.toSimpleGraph.IsTree := ⟨K.connected_toSimpleGraph, acK⟩
  have inK : ∀ x : R, H.connectedComponentMk x = K → ∀ a : R, H.Adj x a → H.connectedComponentMk a = K := by
    intro x hx a h
    rw [← hx]
    exact ConnectedComponent.sound h.symm.reachable
  have nt : Nontrivial K := by
    obtain ⟨a, ha, -, -, -, h, -⟩ := two v hv
    have h' : H.Adj ⟨v, hv⟩ ⟨a, ha⟩ := h
    refine ⟨⟨⟨v, hv⟩, rfl⟩, ⟨⟨a, ha⟩, inK _ rfl _ h'⟩, fun e => ?_⟩
    exact h'.ne (congrArg Subtype.val e)
  obtain ⟨u, deg⟩ := tree.exists_vert_degree_one_of_nontrivial
  obtain ⟨a, ha, b, hb, ab, h1, h2⟩ := two u.1.1 u.1.2
  have h1' : H.Adj u.1 ⟨a, ha⟩ := h1
  have h2' : H.Adj u.1 ⟨b, hb⟩ := h2
  have m1 : (⟨⟨a, ha⟩, inK _ u.2 _ h1'⟩ : K) ∈ K.toSimpleGraph.neighborFinset u := by
    rw [mem_neighborFinset]; exact h1'
  have m2 : (⟨⟨b, hb⟩, inK _ u.2 _ h2'⟩ : K) ∈ K.toSimpleGraph.neighborFinset u := by
    rw [mem_neighborFinset]; exact h2'
  have := card_le_one.1 (le_of_eq deg) _ m1 _ m2
  exact ab (congrArg (fun x : K => x.1.1) this)

/-! ## The arcs of a forest have no cycle -/

/-- The two kinds of vertices. -/
def phi (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv

theorem phi_l (c : Fin n) : phi n (.inl c) = lft c := rfl
theorem phi_r (s : Fin n) : phi n (.inr s) = rgt s := rfl

theorem arc_adj {x y : Fin n ⊕ Fin n} (hT : T ⊆ S) (h : (phi n x, phi n y) ∈ arcE S T) : (gS S).Adj x y := by
  rcases x with c | s <;> rcases y with d | t
  all_goals simp only [phi_l, phi_r] at h
  · rcases bi S T _ h with ⟨a, b, e⟩ | ⟨a, b, e⟩
    · exact absurd (Prod.mk.inj e).2 (lft_ne_rgt _ _)
    · exact absurd (Prod.mk.inj e).1 (lft_ne_rgt _ _)
  · exact gS_lr.2 (hT (mem1.1 h))
  · exact (gS_lr.2 (mem_sdiff.1 (mem2.1 h)).1).symm
  · rcases bi S T _ h with ⟨a, b, e⟩ | ⟨a, b, e⟩
    · exact absurd (Prod.mk.inj e).1.symm (lft_ne_rgt _ _)
    · exact absurd (Prod.mk.inj e).2.symm (lft_ne_rgt _ _)

theorem no_back {x y : Fin n ⊕ Fin n} (h : (phi n x, phi n y) ∈ arcE S T) : (phi n y, phi n x) ∉ arcE S T := by
  intro h'
  rcases x with c | s <;> rcases y with d | t
  all_goals simp only [phi_l, phi_r] at h h'
  · rcases bi S T _ h with ⟨a, b, e⟩ | ⟨a, b, e⟩
    · exact absurd (Prod.mk.inj e).2 (lft_ne_rgt _ _)
    · exact absurd (Prod.mk.inj e).1 (lft_ne_rgt _ _)
  · exact (mem_sdiff.1 (mem2.1 h')).2 (mem1.1 h)
  · exact (mem_sdiff.1 (mem2.1 h)).2 (mem1.1 h')
  · rcases bi S T _ h with ⟨a, b, e⟩ | ⟨a, b, e⟩
    · exact absurd (Prod.mk.inj e).1.symm (lft_ne_rgt _ _)
    · exact absurd (Prod.mk.inj e).2.symm (lft_ne_rgt _ _)

theorem acyclic (hF : LinF S) (P : Proper S T) (hT : T ⊆ S) : arcE S T ∈ acArcs := by
  have p := pinj P hT
  refine mem_acArcs.2 ⟨p, fun R hR => ?_⟩
  have out : ∀ v : R, ∃ w : R, (v.1, w.1) ∈ arcE S T := fun v => by
    obtain ⟨w, hw, h⟩ := hR v.1 v.2
    exact ⟨⟨w, hw⟩, h⟩
  choose next hnext using out
  have inj : Function.Injective next := by
    intro a b e
    have h1 := hnext a
    have h2 := hnext b
    rw [← e] at h2
    exact Subtype.ext (Prod.mk.inj (p.2.2 (mem_coe.2 h1) (mem_coe.2 h2) rfl)).1
  have surj := Finite.injective_iff_surjective.1 inj
  have z := forest_min (gS S) hF.2.2 {x | phi n x ∈ R} fun x hx => by
    obtain ⟨u, hu⟩ := surj ⟨_, hx⟩
    set w := next ⟨_, hx⟩ with hw
    have h1 : (phi n x, phi n ((phi n).symm w.1)) ∈ arcE S T := by
      rw [apply_symm_apply]; exact hnext ⟨_, hx⟩
    have h2 : (phi n ((phi n).symm u.1), phi n x) ∈ arcE S T := by
      rw [apply_symm_apply]
      have := hnext u
      rwa [hu] at this
    refine ⟨(phi n).symm w.1, by simp, (phi n).symm u.1, by simp, fun e => ?_, arc_adj hT h1, (arc_adj hT h2).symm⟩
    rw [← e] at h2
    exact no_back h1 h2
  refine eq_empty_of_forall_notMem fun v hv => ?_
  have : (phi n).symm v ∈ ({x | phi n x ∈ R} : Set _) := by simpa using hv
  rw [z] at this
  exact this

/-! ## The components -/

/-- The component of an edge. -/
def kap (S : Finset (Fin n × Fin n)) (e : Fin n × Fin n) : (gS S).ConnectedComponent :=
  (gS S).connectedComponentMk (.inl e.1)

/-- The edges of a component. -/
def part (S : Finset (Fin n × Fin n)) (C : (gS S).ConnectedComponent) : Finset (Fin n × Fin n) :=
  S.filter fun e => kap S e = C

def comps (S : Finset (Fin n × Fin n)) : Finset (gS S).ConnectedComponent := S.image (kap S)

theorem part_sub (C : (gS S).ConnectedComponent) : part S C ⊆ S := filter_subset _ _

theorem edgesIn_eq (C : (gS S).ConnectedComponent) : edgesIn S C = (part S C).card := rfl

theorem kap_r {e : Fin n × Fin n} (he : e ∈ S) : (gS S).connectedComponentMk (.inr e.2) = kap S e :=
  ConnectedComponent.sound (Adj.reachable (gS_lr.2 (show (e.1, e.2) ∈ S from he)).symm)

/-- The component of a vertex of `Fin (n + n)`. -/
def kv (S : Finset (Fin n × Fin n)) (v : Fin (n + n)) : (gS S).ConnectedComponent :=
  (gS S).connectedComponentMk ((phi n).symm v)

theorem kv_arc (hT : T ⊆ S) {v w : Fin (n + n)} (h : (v, w) ∈ arcE S T) : kv S v = kv S w := by
  refine ConnectedComponent.sound (Adj.reachable (arc_adj hT ?_))
  rwa [apply_symm_apply, apply_symm_apply]

/-- The arcs of the component `C`. -/
def arcC (S T : Finset (Fin n × Fin n)) (C : (gS S).ConnectedComponent) : Finset (Fin (n + n) × Fin (n + n)) :=
  arcE (part S C) (T.filter fun e => kap S e = C)

theorem mem_arcC (hT : T ⊆ S) (C : (gS S).ConnectedComponent) (q : Fin (n + n) × Fin (n + n)) :
    q ∈ arcC S T C ↔ q ∈ arcE S T ∧ kv S q.1 = C := by
  have l : ∀ c, kv S (lft c) = (gS S).connectedComponentMk (.inl c) := fun c => by
    unfold kv; rw [← phi_l, symm_apply_apply]
  have r : ∀ s, kv S (rgt s) = (gS S).connectedComponentMk (.inr s) := fun s => by
    unfold kv; rw [← phi_r, symm_apply_apply]
  unfold arcC
  constructor
  · intro h
    rcases bi _ _ _ h with ⟨c, s, rfl⟩ | ⟨s, c, rfl⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem1.1 h)
      exact ⟨mem1.2 h1, (l c).trans h2⟩
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 (mem2.1 h)
      obtain ⟨a, b⟩ := mem_filter.1 h1
      refine ⟨mem2.2 (mem_sdiff.2 ⟨a, fun t => h2 (mem_filter.2 ⟨t, b⟩)⟩), (r s).trans ?_⟩
      exact (kap_r a).trans b
  · rintro ⟨h, k⟩
    rcases bi _ _ _ h with ⟨c, s, rfl⟩ | ⟨s, c, rfl⟩
    · have m := mem1.1 h
      have e : kap S (c, s) = C := (l c).symm.trans k
      exact mem1.2 (mem_filter.2 ⟨m, e⟩)
    · obtain ⟨a, b⟩ := mem_sdiff.1 (mem2.1 h)
      have e : kap S (c, s) = C := (kap_r a).symm.trans ((r s).symm.trans k)
      exact mem2.2 (mem_sdiff.2 ⟨mem_filter.2 ⟨a, e⟩, fun t => b (mem_filter.1 t).1⟩)

theorem arcC_sub (hT : T ⊆ S) (C : (gS S).ConnectedComponent) : arcC S T C ⊆ arcE S T := fun q h =>
  ((mem_arcC hT C q).1 h).1

/-- The last vertex of the path of `v` is in the component of `v`. -/
theorem en_kv (hT : T ⊆ S) (ac : arcE S T ∈ acArcs) (v : Fin (n + n)) : kv S (en (arcE S T) v) = kv S v := by
  have he := en_spec ac
  have z := (mem_acArcs.1 ac).2 (univ.filter fun v => kv S (en (arcE S T) v) ≠ kv S v) fun v hv => by
    have h := (mem_filter.1 hv).2
    by_cases q : ∃ w, (v, w) ∈ arcE S T
    · obtain ⟨w, hw⟩ := q
      refine ⟨w, mem_filter.2 ⟨mem_univ _, ?_⟩, hw⟩
      rw [← he.step v w hw, ← kv_arc hT hw]
      exact h
    · push Not at q
      exact absurd (by rw [he.self v q]) h
  by_contra ne
  have : v ∈ univ.filter fun v => kv S (en (arcE S T) v) ≠ kv S v := mem_filter.2 ⟨mem_univ _, ne⟩
  rw [z] at this
  exact notMem_empty _ this

theorem en_part (hT : T ⊆ S) (ac : arcE S T ∈ acArcs) (C : (gS S).ConnectedComponent) {v : Fin (n + n)} (hv : kv S v = C) :
    en (arcC S T C) v = en (arcE S T) v := by
  have he := en_spec ac
  have acC : arcC S T C ∈ acArcs := acArcs_mono ac (arcC_sub hT C)
  set e' : Fin (n + n) → Fin (n + n) := fun v => if kv S v = C then en (arcE S T) v else v with he'
  have E' : IsEnd (arcC S T C) e' := by
    refine ⟨fun v w h => ?_, fun v w h => ?_, fun v h => ?_, fun a b ha hb h => ?_⟩
    · obtain ⟨h1, h2⟩ := (mem_arcC hT C _).1 h
      change kv S (e' v) = C at h2
      simp only [he'] at h1 h2
      by_cases c : kv S v = C
      · rw [if_pos c] at h1
        exact he.out v w h1
      · rw [if_neg c] at h2
        exact c h2
    · obtain ⟨h1, h2⟩ := (mem_arcC hT C _).1 h
      change kv S v = C at h2
      have c : kv S w = C := (kv_arc hT h1).symm.trans h2
      simp only [he', if_pos h2, if_pos c]
      exact he.step v w h1
    · simp only [he']
      split_ifs with c
      · exact he.self v fun w q => h w ((mem_arcC hT C _).2 ⟨q, c⟩)
      · rfl
    · have up : ∀ a, (∀ v, (v, a) ∉ arcC S T C) → kv S a = C → ∀ v, (v, a) ∉ arcE S T := by
        intro a ha c v q
        exact ha v ((mem_arcC hT C _).2 ⟨q, (kv_arc hT q).trans c⟩)
      simp only [he'] at h
      by_cases ca : kv S a = C <;> by_cases cb : kv S b = C
      · rw [if_pos ca, if_pos cb] at h
        exact he.inj a b (up a ha ca) (up b hb cb) h
      · rw [if_pos ca, if_neg cb] at h
        exact absurd ((congrArg (kv S) h).symm.trans ((en_kv hT ac a).trans ca)) cb
      · rw [if_neg ca, if_pos cb] at h
        exact absurd ((congrArg (kv S) h).trans ((en_kv hT ac b).trans cb)) ca
      · rwa [if_neg ca, if_neg cb] at h
  have u := IsEnd.unique acC (en_spec acC) E'
  rw [u]
  simp only [he', if_pos hv]

/-! ## The number of the paths from a symbol to a column -/

theorem proper_part (P : Proper S T) (C : (gS S).ConnectedComponent) : Proper (part S C) (T.filter fun e => kap S e = C) := by
  intro e he f hf ne q
  obtain ⟨a, b⟩ := mem_filter.1 he
  obtain ⟨c, d⟩ := mem_filter.1 hf
  have h := P e a f c ne q
  simp only [mem_filter, b, d, and_true]
  exact h

/-- On one component there is at most one path between the two sides. -/
theorem one_source (hT : T ⊆ S) (C : (gS S).ConnectedComponent) (ac : arcC S T C ∈ acArcs) :
    (sc (arcC S T C)).card + (cs (arcC S T C)).card ≤ 1 := by
  set E := arcC S T C with hE
  have he := en_spec ac
  have const : ∀ x y : Fin n ⊕ Fin n, (gS S).Reachable x y → (gS S).connectedComponentMk x = C →
      en E (phi n x) = en E (phi n y) := by
    intro x y h
    rw [reachable_iff_reflTransGen] at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => rfl
    | @head a c h h' ih =>
      intro ka
      have kc : (gS S).connectedComponentMk c = C := (ConnectedComponent.sound h.symm.reachable).trans ka
      refine Eq.trans ?_ (ih kc)
      have arc : ∀ (cc ss : Fin n), (cc, ss) ∈ S → (gS S).connectedComponentMk (.inl cc) = C →
          en E (lft cc) = en E (rgt ss) := by
        intro cc ss m k
        by_cases t : (cc, ss) ∈ T
        · exact he.step _ _ (mem1.2 (mem_filter.2 ⟨t, k⟩))
        · refine (he.step _ _ (mem2.2 (mem_sdiff.2 ⟨mem_filter.2 ⟨m, k⟩, fun q => t (mem_filter.1 q).1⟩))).symm
      rcases a with a | a <;> rcases c with c | c
      · exact absurd h gS_ll
      · exact arc a c (gS_lr.1 h) ka
      · exact (arc c a (gS_lr.1 h.symm) kc).symm
      · exact absurd h gS_rr
  -- a source of a path between the two sides
  set Q := (univ.filter fun x : Fin n ⊕ Fin n => (∀ v, (v, phi n x) ∉ E) ∧ en E (phi n x) ≠ phi n x ∧
    (gS S).connectedComponentMk x = C) with hQ
  have one : Q.card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, b1, b2, b3⟩ := mem_filter.1 hb
    have h := const a b (ConnectedComponent.exact (a3.trans b3.symm)) a3
    exact (phi n).injective (he.inj _ _ a1 b1 h)
  have comp : ∀ x : Fin n ⊕ Fin n, en E (phi n x) ≠ phi n x → (gS S).connectedComponentMk x = C := by
    intro x h
    have out : ∃ w, (phi n x, w) ∈ E := by
      by_contra no
      push Not at no
      exact h (he.self _ no)
    obtain ⟨w, hw⟩ := out
    have := ((mem_arcC hT C _).1 hw).2
    change (gS S).connectedComponentMk ((phi n).symm (phi n x)) = C at this
    rwa [symm_apply_apply] at this
  have m1 : (sc E).image (fun s => (Sum.inr s : Fin n ⊕ Fin n)) ⊆ Q := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, c, h2⟩ := mem_filter.1 hs
    have ne : en E (phi n (.inr s)) ≠ phi n (.inr s) := by
      rw [phi_r, h2]; exact lft_ne_rgt _ _
    exact mem_filter.2 ⟨mem_univ _, mem_i1.1 h1, ne, comp _ ne⟩
  have m2 : (cs E).image (fun c => (Sum.inl c : Fin n ⊕ Fin n)) ⊆ Q := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, s, h2⟩ := mem_filter.1 hc
    have ne : en E (phi n (.inl c)) ≠ phi n (.inl c) := by
      rw [phi_l, h2]; exact (lft_ne_rgt _ _).symm
    exact mem_filter.2 ⟨mem_univ _, mem_i2.1 h1, ne, comp _ ne⟩
  have dis : Disjoint ((sc E).image fun s => (Sum.inr s : Fin n ⊕ Fin n)) ((cs E).image fun c => Sum.inl c) := by
    refine disjoint_left.2 fun x h h' => ?_
    obtain ⟨_, -, rfl⟩ := mem_image.1 h
    obtain ⟨_, -, q⟩ := mem_image.1 h'
    exact Sum.inl_ne_inr q
  have c := card_le_card (union_subset m1 m2)
  rw [card_union_of_disjoint dis, card_image_of_injective _ Sum.inr_injective,
    card_image_of_injective _ Sum.inl_injective] at c
  omega

/-- The number of the edges of the first and of the second colour in a component. -/
def k1C (S T : Finset (Fin n × Fin n)) (C : (gS S).ConnectedComponent) : ℕ := (T.filter fun e => kap S e = C).card
def k2C (S T : Finset (Fin n × Fin n)) (C : (gS S).ConnectedComponent) : ℕ := (part S C \ T.filter fun e => kap S e = C).card

theorem k_add (hT : T ⊆ S) (C : (gS S).ConnectedComponent) : k1C S T C + k2C S T C = (part S C).card := by
  have h : T.filter (fun e => kap S e = C) ⊆ part S C := fun e he =>
    mem_filter.2 ⟨hT (mem_filter.1 he).1, (mem_filter.1 he).2⟩
  unfold k1C k2C
  rw [add_comm, card_sdiff_add_card_eq_card h]

theorem sc_part (hF : LinF S) (P : Proper S T) (hT : T ⊆ S) (C : (gS S).ConnectedComponent) :
    (sc (arcC S T C)).card = (if k1C S T C < k2C S T C then 1 else 0) ∧
      k1C S T C ≤ k2C S T C + 1 ∧ k2C S T C ≤ k1C S T C + 1 := by
  have h : T.filter (fun e => kap S e = C) ⊆ part S C := fun e he =>
    mem_filter.2 ⟨hT (mem_filter.1 he).1, (mem_filter.1 he).2⟩
  have PC := proper_part P C
  have acC : arcC S T C ∈ acArcs := acArcs_mono (acyclic hF P hT) (arcC_sub hT C)
  have b := balance acC (bi _ _)
  have c1 : (o1 (arcC S T C)).card + k1C S T C = n := card_o1' PC h
  have c2 : (o2 (arcC S T C)).card + k2C S T C = n := card_o2' PC h
  have o := one_source hT C acC
  split_ifs <;> omega

/-- The components in which the second colour is the larger one. -/
def Vs (S T : Finset (Fin n × Fin n)) : Finset (gS S).ConnectedComponent :=
  (comps S).filter fun C => k1C S T C < k2C S T C

theorem sc_card (hF : LinF S) (P : Proper S T) (hT : T ⊆ S) : (sc (arcE S T)).card = (Vs S T).card := by
  have ac := acyclic hF P hT
  have he := en_spec ac
  have acC : ∀ C, arcC S T C ∈ acArcs := fun C => acArcs_mono ac (arcC_sub hT C)
  have kr : ∀ s, kv S (rgt s) = (gS S).connectedComponentMk (.inr s) := fun s => by
    unfold kv; rw [← phi_r, symm_apply_apply]
  -- a symbol of `sc` of a component is in this component
  have inC : ∀ C, ∀ s ∈ sc (arcC S T C), kv S (rgt s) = C ∧ C ∈ comps S := by
    intro C s hs
    obtain ⟨-, c, h⟩ := mem_filter.1 hs
    have out : ∃ w, (rgt s, w) ∈ arcC S T C := by
      by_contra no
      push Not at no
      have := (en_spec (acC C)).self _ no
      exact lft_ne_rgt c s (h.symm.trans this)
    obtain ⟨w, hw⟩ := out
    have k := ((mem_arcC hT C _).1 hw).2
    refine ⟨k, ?_⟩
    obtain ⟨c', hc'⟩ : ∃ c', (c', s) ∈ part S C := by
      rcases bi _ _ _ hw with ⟨a, b, e⟩ | ⟨a, b, e⟩
      · exact absurd (Prod.mk.inj e).1.symm (lft_ne_rgt _ _)
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [e2] at hw
        exact ⟨b, (mem_sdiff.1 (mem2.1 hw)).1⟩
    obtain ⟨m, q⟩ := mem_filter.1 hc'
    exact mem_image.2 ⟨_, m, q⟩
  have split : sc (arcE S T) = (comps S).biUnion fun C => sc (arcC S T C) := by
    ext s
    rw [mem_biUnion]
    constructor
    · intro hs
      obtain ⟨h1, c, h2⟩ := mem_filter.1 hs
      refine ⟨kv S (rgt s), ?_, ?_⟩
      · have out : ∃ w, (rgt s, w) ∈ arcE S T := by
          by_contra no
          push Not at no
          exact lft_ne_rgt c s (h2.symm.trans (he.self _ no))
        obtain ⟨w, hw⟩ := out
        rcases bi _ _ _ hw with ⟨a, b, e⟩ | ⟨a, b, e⟩
        · exact absurd (Prod.mk.inj e).1.symm (lft_ne_rgt _ _)
        · obtain ⟨e1, e2⟩ := Prod.mk.inj e
          rw [e2] at hw
          have m := (mem_sdiff.1 (mem2.1 hw)).1
          exact mem_image.2 ⟨_, m, (kap_r m).symm.trans (kr s).symm⟩
      · refine mem_filter.2 ⟨mem_i1.2 fun v q => mem_i1.1 h1 v (arcC_sub hT _ q), c, ?_⟩
        rw [en_part hT ac _ rfl]; exact h2
    · rintro ⟨C, -, hs⟩
      have k := (inC C s hs).1
      obtain ⟨h1, c, h2⟩ := mem_filter.1 hs
      refine mem_filter.2 ⟨mem_i1.2 fun v q => mem_i1.1 h1 v ((mem_arcC hT C _).2 ⟨q, (kv_arc hT q).trans k⟩), c, ?_⟩
      rw [← en_part hT ac C k]; exact h2
  rw [split, card_biUnion]
  · unfold Vs
    rw [card_filter]
    exact sum_congr rfl fun C _ => (sc_part hF P hT C).1
  · intro C _ C' _ ne
    exact disjoint_left.2 fun s h h' => ne ((inC C s h).1.symm.trans (inC C' s h').1)

/-! ## The proper colourings -/

theorem sum_part (hT : T ⊆ S) : ∑ C ∈ comps S, (part S C).card = S.card ∧ ∑ C ∈ comps S, k1C S T C = T.card := by
  constructor
  · exact (card_eq_sum_card_fiberwise fun e he => mem_coe.2 (mem_image_of_mem _ he)).symm
  · exact (card_eq_sum_card_fiberwise fun e he => mem_coe.2 (mem_image_of_mem _ (hT he))).symm

/-- The components of odd and of even length. -/
def Od (S : Finset (Fin n × Fin n)) : Finset (gS S).ConnectedComponent := (comps S).filter fun C => Odd (part S C).card
def Ev (S : Finset (Fin n × Fin n)) : Finset (gS S).ConnectedComponent := (comps S).filter fun C => ¬Odd (part S C).card

theorem comps_pos {C : (gS S).ConnectedComponent} : C ∈ comps S ↔ 0 < (part S C).card := by
  unfold comps part
  rw [card_pos]
  simp only [mem_image, Finset.Nonempty, mem_filter]

theorem oddP_eq : oddP S = (Od S).card := by
  unfold oddP Od
  refine congrArg card ?_
  ext C
  rw [Finset.mem_filter, Finset.mem_filter, and_iff_right (mem_univ C), edgesIn_eq, comps_pos]
  exact ⟨fun h => ⟨h.pos, h⟩, fun h => h.2⟩

theorem evenP_eq : evenP S = (Ev S).card := by
  unfold evenP Ev
  refine congrArg card ?_
  ext C
  rw [Finset.mem_filter, Finset.mem_filter, and_iff_right (mem_univ C), edgesIn_eq, comps_pos, Nat.not_odd_iff_even]
  exact and_comm

theorem Vs_sub (hF : LinF S) (P : Proper S T) (hT : T ⊆ S) : Vs S T ⊆ Od S := by
  intro C hC
  obtain ⟨h1, h2⟩ := mem_filter.1 hC
  refine mem_filter.2 ⟨h1, ?_⟩
  have s := sc_part hF P hT C
  have a := k_add hT C
  rw [Nat.odd_iff]
  omega

/-- The number of the columns without arc. -/
theorem two_T (hF : LinF S) (P : Proper S T) (hT : T ⊆ S) : 2 * T.card + 2 * (Vs S T).card = S.card + oddP S := by
  obtain ⟨s1, s2⟩ := sum_part hT
  rw [oddP_eq, ← s1, ← s2]
  unfold Vs Od
  rw [card_filter, card_filter, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun C _ => ?_
  have s := sc_part hF P hT C
  have a := k_add hT C
  simp only [Nat.odd_iff]
  split_ifs <;> omega

/-! ## All the colourings -/

/-- Change the colours in the components of `J`. -/
def flip (S T : Finset (Fin n × Fin n)) (J : Finset (gS S).ConnectedComponent) : Finset (Fin n × Fin n) :=
  S.filter fun e => ¬(e ∈ T ↔ kap S e ∈ J)

theorem adj_kap {e f : Fin n × Fin n} (he : e ∈ S) (hf : f ∈ S) (q : e.1 = f.1 ∨ e.2 = f.2) : kap S e = kap S f := by
  rcases q with q | q
  · unfold kap; rw [q]
  · rw [← kap_r he, ← kap_r hf, q]

theorem proper_flip (P : Proper S T) (J : Finset (gS S).ConnectedComponent) : Proper S (flip S T J) := by
  intro e he f hf ne q
  have h := P e he f hf ne q
  have k := adj_kap he hf q
  unfold flip
  simp only [mem_filter, he, hf, true_and, k]
  tauto

/-- There is a proper colouring. -/
theorem exists_proper (S : Finset (Fin n × Fin n)) (hF : LinF S) : ∃ T ⊆ S, Proper S T := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, Subset.rfl, fun e he => absurd he (notMem_empty _)⟩
    -- a leaf
    have leaf : ∃ e ∈ S, (∀ f ∈ S, f.1 = e.1 → f = e) ∨ ∀ f ∈ S, f.2 = e.2 → f = e := by
      by_contra no
      push Not at no
      have z := forest_min (gS S) hF.2.2 {x | ∃ y, (gS S).Adj x y} fun x hx => by
        have two : ∀ e ∈ S, ∀ x : Fin n ⊕ Fin n, x = .inl e.1 ∨ x = .inr e.2 →
            ∃ a b, a ≠ b ∧ (gS S).Adj x a ∧ (gS S).Adj x b := by
          intro e he x hx
          obtain ⟨⟨f, hf, f1, f2⟩, ⟨g, hg, g1, g2⟩⟩ := no e he
          rcases hx with rfl | rfl
          · have m : (e.1, f.2) ∈ S := by rw [← f1]; exact hf
            refine ⟨.inr e.2, .inr f.2, fun q => f2 (Prod.ext f1 (Sum.inr.inj q).symm), gS_lr.2 he, gS_lr.2 m⟩
          · have m : (g.1, e.2) ∈ S := by rw [← g1]; exact hg
            refine ⟨.inl e.1, .inl g.1, fun q => g2 (Prod.ext (Sum.inl.inj q).symm g1), (gS_lr.2 he).symm,
              (gS_lr.2 m).symm⟩
        obtain ⟨y, hy⟩ := hx
        have : ∃ e ∈ S, x = .inl e.1 ∨ x = .inr e.2 := by
          rcases x with c | s <;> rcases y with d | t
          · exact absurd hy gS_ll
          · exact ⟨_, gS_lr.1 hy, .inl rfl⟩
          · exact ⟨_, gS_lr.1 hy.symm, .inr rfl⟩
          · exact absurd hy gS_rr
        obtain ⟨e, he, h⟩ := this
        obtain ⟨a, b, ab, h1, h2⟩ := two e he x h
        exact ⟨a, ⟨x, h1.symm⟩, b, ⟨x, h2.symm⟩, ab, h1, h2⟩
      obtain ⟨e, he⟩ := ne
      have : (Sum.inl e.1 : Fin n ⊕ Fin n) ∈ ({x | ∃ y, (gS S).Adj x y} : Set _) := ⟨_, gS_lr.2 he⟩
      rw [z] at this
      exact this
    obtain ⟨e, he, lf⟩ := leaf
    have sub : S.erase e ⊂ S := erase_ssubset he
    have hF' : LinF (S.erase e) := by
      refine ⟨fun c => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hF.1 c),
        fun s => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hF.2.1 s), ?_⟩
      refine hF.2.2.anti ?_
      intro a b h
      rcases a with a | a <;> rcases b with b | b
      · exact absurd h gS_ll
      · exact gS_lr.2 (mem_of_mem_erase (gS_lr.1 h))
      · exact (gS_lr.2 (mem_of_mem_erase (gS_lr.1 h.symm))).symm
      · exact absurd h gS_rr
    obtain ⟨T, hT, P⟩ := ih _ sub hF'
    have eT : e ∉ T := fun q => notMem_erase _ _ (hT q)
    -- the other edge at the other end
    have other : ∃ T' : Finset (Fin n × Fin n), T' ⊆ S.erase e ∧ Proper (S.erase e) T' ∧
        ∀ f ∈ S.erase e, ∀ g ∈ S.erase e, (f.1 = e.1 ∨ f.2 = e.2) → (g.1 = e.1 ∨ g.2 = e.2) → f = g := by
      refine ⟨T, hT, P, fun f hf g hg a b => ?_⟩
      obtain ⟨fe, fS⟩ := mem_erase.1 hf
      obtain ⟨ge, gS'⟩ := mem_erase.1 hg
      rcases lf with lf | lf
      · have a2 : f.2 = e.2 := a.resolve_left fun q => fe (lf f fS q)
        have b2 : g.2 = e.2 := b.resolve_left fun q => ge (lf g gS' q)
        by_contra ne'
        have sub3 : ({e, f, g} : Finset _) ⊆ S.filter fun x => x.2 = e.2 := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          exacts [mem_filter.2 ⟨he, rfl⟩, mem_filter.2 ⟨fS, a2⟩, mem_filter.2 ⟨gS', b2⟩]
        have c := card_le_card sub3
        rw [card_insert_of_notMem, card_pair ne'] at c
        · have := hF.2.1 e.2
          omega
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fe.symm, ge.symm⟩
      · have a1 : f.1 = e.1 := a.resolve_right fun q => fe (lf f fS q)
        have b1 : g.1 = e.1 := b.resolve_right fun q => ge (lf g gS' q)
        by_contra ne'
        have sub3 : ({e, f, g} : Finset _) ⊆ S.filter fun x => x.1 = e.1 := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          exacts [mem_filter.2 ⟨he, rfl⟩, mem_filter.2 ⟨fS, a1⟩, mem_filter.2 ⟨gS', b1⟩]
        have c := card_le_card sub3
        rw [card_insert_of_notMem, card_pair ne'] at c
        · have := hF.1 e.1
          omega
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fe.symm, ge.symm⟩
    obtain ⟨T', hT', P', uniq⟩ := other
    -- the colour of the leaf
    set good : Prop := ∀ f ∈ S.erase e, (f.1 = e.1 ∨ f.2 = e.2) → f ∉ T' with hgood
    set T2 := if good then insert e T' else T' with hT2
    have eT' : e ∉ T' := fun q => notMem_erase _ _ (hT' q)
    have mem2' : ∀ x ∈ S.erase e, (x ∈ T2 ↔ x ∈ T') := by
      intro x hx
      simp only [hT2]
      split_ifs
      · rw [mem_insert, or_iff_right (mem_erase.1 hx).1]
      · rfl
    have meme : e ∈ T2 ↔ good := by
      simp only [hT2]
      split_ifs with g
      · exact iff_of_true (mem_insert_self _ _) g
      · exact iff_of_false eT' g
    have key : ∀ f ∈ S.erase e, (e.1 = f.1 ∨ e.2 = f.2) → (e ∈ T2 ↔ f ∉ T2) := by
      intro f hf q
      have q' : f.1 = e.1 ∨ f.2 = e.2 := q.imp Eq.symm Eq.symm
      rw [meme, mem2' f hf]
      constructor
      · exact fun g => g f hf q'
      · intro nf g hg qg
        rwa [uniq g hg f hf qg q']
    refine ⟨T2, fun x hx => ?_, fun a ha c hc ne' q => ?_⟩
    · by_cases xe : x = e
      · rw [xe]; exact he
      have : x ∈ T' := by
        simp only [hT2] at hx
        split_ifs at hx
        · exact (mem_insert.1 hx).resolve_left xe
        · exact hx
      exact mem_of_mem_erase (hT' this)
    by_cases ae : a = e
    · subst ae
      exact key c (mem_erase.2 ⟨ne'.symm, hc⟩) q
    by_cases ce : c = e
    · subst ce
      have h := key a (mem_erase.2 ⟨ae, ha⟩) (q.imp Eq.symm Eq.symm)
      rw [h, not_not]
    have a' : a ∈ S.erase e := Finset.mem_erase.2 ⟨ae, ha⟩
    have c' : c ∈ S.erase e := Finset.mem_erase.2 ⟨ce, hc⟩
    have h : a ∈ T' ↔ c ∉ T' := P' a a' c c' ne' q
    exact (mem2' a a').trans (h.trans (not_congr (mem2' c c')).symm)

/-- The proper colourings are the flips of one of them. -/
theorem proper_iff {T0 : Finset (Fin n × Fin n)} (h0 : T0 ⊆ S) (P0 : Proper S T0) :
    (S.powerset.filter (Proper S)) = (comps S).powerset.image (flip S T0) ∧
      Set.InjOn (flip S T0) ((comps S).powerset : Set (Finset (gS S).ConnectedComponent)) := by
  have mf : ∀ (J : Finset (gS S).ConnectedComponent), ∀ e ∈ S, (e ∈ flip S T0 J ↔ ¬(e ∈ T0 ↔ kap S e ∈ J)) :=
    fun J e he => by
      unfold flip
      rw [mem_filter, and_iff_right he]
  refine ⟨?_, fun J hJ J' hJ' h => ?_⟩
  swap
  · have sub : ∀ A B : Finset (gS S).ConnectedComponent, A ⊆ comps S → flip S T0 A = flip S T0 B → A ⊆ B := by
      intro A B hA q C hC
      obtain ⟨e, he, rfl⟩ := mem_image.1 (hA hC)
      have h1 := mf A e he
      have h2 := mf B e he
      rw [q] at h1
      have := h1.symm.trans h2
      tauto
    exact Subset.antisymm (sub J J' (mem_powerset.1 hJ) h) (sub J' J (mem_powerset.1 hJ') h.symm)
  ext T
  rw [mem_filter, mem_powerset, mem_image]
  constructor
  · rintro ⟨hT, P⟩
    -- the two colourings differ by a constant on every component
    have d : ∀ e ∈ S, ∀ f ∈ S, (e.1 = f.1 ∨ e.2 = f.2) → ((e ∈ T ↔ e ∈ T0) ↔ (f ∈ T ↔ f ∈ T0)) := by
      intro e he f hf q
      by_cases ne : e = f
      · rw [ne]
      have a := P e he f hf ne q
      have b := P0 e he f hf ne q
      tauto
    have const : ∀ e ∈ S, ∀ f ∈ S, kap S e = kap S f → ((e ∈ T ↔ e ∈ T0) ↔ (f ∈ T ↔ f ∈ T0)) := by
      intro e he f hf k
      have walk : ∀ x y : Fin n ⊕ Fin n, (gS S).Reachable x y → ∀ g ∈ S, x = .inl g.1 ∨ x = .inr g.2 →
          ∀ g' ∈ S, y = .inl g'.1 ∨ y = .inr g'.2 → ((g ∈ T ↔ g ∈ T0) ↔ (g' ∈ T ↔ g' ∈ T0)) := by
        intro x y h
        rw [reachable_iff_reflTransGen] at h
        have share : ∀ x : Fin n ⊕ Fin n, ∀ g g' : Fin n × Fin n, x = .inl g.1 ∨ x = .inr g.2 →
            x = .inl g'.1 ∨ x = .inr g'.2 → g.1 = g'.1 ∨ g.2 = g'.2 := by
          intro x g g' a b
          rcases a with a | a <;> rcases b with b | b <;> rw [a] at b
          · exact .inl (Sum.inl.inj b)
          · exact absurd b Sum.inl_ne_inr
          · exact absurd b Sum.inr_ne_inl
          · exact .inr (Sum.inr.inj b)
        induction h using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro g hg a g' hg' b
          exact d g hg g' hg' (share _ g g' a b)
        | @head x z h h' ih =>
          intro g hg a g' hg' b
          have mid : ∃ m ∈ S, (x = .inl m.1 ∨ x = .inr m.2) ∧ (z = .inl m.1 ∨ z = .inr m.2) := by
            rcases x with x | x <;> rcases z with z | z
            · exact absurd h gS_ll
            · exact ⟨_, gS_lr.1 h, .inl rfl, .inr rfl⟩
            · exact ⟨_, gS_lr.1 h.symm, .inr rfl, .inl rfl⟩
            · exact absurd h gS_rr
          obtain ⟨m, mS, m1, m2⟩ := mid
          exact (d g hg m mS (share _ g m a m1)).trans (ih m mS m2 g' hg' b)
      exact walk _ _ (ConnectedComponent.exact k) e he (.inl rfl) f hf (.inl rfl)
    set J := (comps S).filter fun C => ∃ e ∈ S, kap S e = C ∧ ¬(e ∈ T ↔ e ∈ T0) with hJ
    refine ⟨J, mem_powerset.2 (filter_subset _ _), ?_⟩
    ext e
    by_cases he : e ∈ S
    swap
    · exact iff_of_false (fun q => he (mem_filter.1 q).1) fun q => he (hT q)
    have m : kap S e ∈ J ↔ ¬(e ∈ T ↔ e ∈ T0) := by
      rw [hJ, mem_filter]
      constructor
      · rintro ⟨-, f, hf, k, q⟩ h
        exact q ((const f hf e he k).2 h)
      · exact fun q => ⟨mem_image_of_mem _ he, e, he, rfl, q⟩
    rw [mf J e he, m]
    tauto
  · rintro ⟨J, -, rfl⟩
    exact ⟨filter_subset _ _, proper_flip P0 J⟩

theorem Vs_flip (hF : LinF S) {T0 : Finset (Fin n × Fin n)} (h0 : T0 ⊆ S) (P0 : Proper S T0)
    (J : Finset (gS S).ConnectedComponent) : (Vs S (flip S T0 J)).card = (symmDiff (J ∩ Od S) (Vs S T0)).card := by
  have hT : flip S T0 J ⊆ S := filter_subset _ _
  have P := proper_flip P0 J
  have swap : ∀ C ∈ comps S, k1C S (flip S T0 J) C = (if C ∈ J then k2C S T0 C else k1C S T0 C) ∧
      k2C S (flip S T0 J) C = (if C ∈ J then k1C S T0 C else k2C S T0 C) := by
    intro C _
    have e1 : (flip S T0 J).filter (fun e => kap S e = C) =
        if C ∈ J then part S C \ T0.filter (fun e => kap S e = C) else T0.filter fun e => kap S e = C := by
      ext e
      split_ifs with q <;> simp only [flip, part, mem_filter, mem_sdiff]
      · constructor
        · rintro ⟨⟨a, b⟩, c⟩
          exact ⟨⟨a, c⟩, fun h => b (iff_of_true h.1 (c ▸ q))⟩
        · rintro ⟨⟨a, c⟩, b⟩
          exact ⟨⟨a, fun h => b ⟨h.2 (c ▸ q), c⟩⟩, c⟩
      · constructor
        · rintro ⟨⟨a, b⟩, c⟩
          refine ⟨?_, c⟩
          by_contra h
          exact b (iff_of_false h (c ▸ q))
        · rintro ⟨a, c⟩
          exact ⟨⟨h0 a, fun h => q (c ▸ h.1 a)⟩, c⟩
    have h : T0.filter (fun e => kap S e = C) ⊆ part S C := fun e he =>
      mem_filter.2 ⟨h0 (mem_filter.1 he).1, (mem_filter.1 he).2⟩
    unfold k1C k2C
    rw [e1]
    split_ifs with q
    · exact ⟨rfl, by rw [sdiff_sdiff_right_self]; exact congrArg card (inf_of_le_right h)⟩
    · exact ⟨rfl, rfl⟩
  refine congrArg card ?_
  ext C
  rw [mem_symmDiff, mem_inter]
  have v0 := Vs_sub hF P0 h0
  by_cases hC : C ∈ comps S
  swap
  · refine iff_of_false (fun h => hC (mem_filter.1 h).1) ?_
    rintro (⟨⟨-, h⟩, -⟩ | ⟨h, -⟩)
    exacts [hC (mem_filter.1 h).1, hC (mem_filter.1 h).1]
  obtain ⟨a, b⟩ := swap C hC
  have s := sc_part hF P0 h0 C
  have add := k_add h0 C
  have od : C ∈ Od S ↔ k1C S T0 C ≠ k2C S T0 C := by
    unfold Od
    rw [mem_filter, and_iff_right hC, Nat.odd_iff]
    omega
  have v : C ∈ Vs S T0 ↔ k1C S T0 C < k2C S T0 C := by
    unfold Vs; rw [mem_filter, and_iff_right hC]
  have v' : C ∈ Vs S (flip S T0 J) ↔ k1C S (flip S T0 J) C < k2C S (flip S T0 J) C := by
    unfold Vs; rw [mem_filter, and_iff_right hC]
  rw [v', v, od, a, b]
  by_cases q : C ∈ J
  · simp [q]
    omega
  · simp [q]

/-- The sum over the proper colourings of a function of the number of the paths from a symbol to a column. -/
theorem sum_proper (hF : LinF S) (f : ℕ → ℕ) :
    ∑ T ∈ S.powerset.filter (Proper S), f (Vs S T).card =
      2 ^ evenP S * ∑ j ∈ range (oddP S + 1), (oddP S).choose j * f j := by
  obtain ⟨T0, h0, P0⟩ := exists_proper S hF
  obtain ⟨img, inj⟩ := proper_iff h0 P0
  rw [img, sum_image inj]
  simp only [Vs_flip hF h0 P0]
  have split : comps S = Od S ∪ Ev S := (filter_union_filter_not_eq _ _).symm
  have dis : Disjoint (Od S) (Ev S) := disjoint_filter_filter_not _ _ _
  have prod : ∑ J ∈ (comps S).powerset, f (symmDiff (J ∩ Od S) (Vs S T0)).card =
      ∑ q ∈ (Od S).powerset ×ˢ (Ev S).powerset, f (symmDiff q.1 (Vs S T0)).card := by
    refine sum_nbij' (fun J => (J ∩ Od S, J ∩ Ev S)) (fun q => q.1 ∪ q.2) (fun J _ => ?_) (fun q hq => ?_)
      (fun J hJ => ?_) (fun q hq => ?_) fun J _ => rfl
    · exact mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_powerset.2 inter_subset_right⟩
    · obtain ⟨a, b⟩ := mem_product.1 hq
      rw [mem_powerset, split]
      exact union_subset_union (mem_powerset.1 a) (mem_powerset.1 b)
    · rw [← inter_union_distrib_left, ← split]
      exact inter_eq_left.2 (mem_powerset.1 hJ)
    · obtain ⟨a, b⟩ := mem_product.1 hq
      have a := mem_powerset.1 a
      have b := mem_powerset.1 b
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [union_inter_distrib_right, inter_eq_left.2 a, (disjoint_of_subset_left b dis.symm).eq_bot]
        exact union_empty _
      · dsimp only
        rw [union_inter_distrib_right, inter_eq_left.2 b, (disjoint_of_subset_left a dis).eq_bot]
        exact empty_union _
  rw [prod, sum_product]
  simp only [sum_const, smul_eq_mul, card_powerset]
  rw [← mul_sum, evenP_eq, oddP_eq]
  congr 1
  have v0 := Vs_sub hF P0 h0
  have m : ∀ W ∈ (Od S).powerset, symmDiff W (Vs S T0) ∈ (Od S).powerset := fun W hW => by
    refine mem_powerset.2 fun x hx => ?_
    rcases mem_symmDiff.1 hx with ⟨h, -⟩ | ⟨h, -⟩
    exacts [mem_powerset.1 hW h, v0 h]
  have flipv : ∑ W ∈ (Od S).powerset, f (symmDiff W (Vs S T0)).card = ∑ W ∈ (Od S).powerset, f W.card :=
    sum_nbij' (fun W => symmDiff W (Vs S T0)) (fun W => symmDiff W (Vs S T0)) m m
      (fun W _ => symmDiff_symmDiff_cancel_right _ _) (fun W _ => symmDiff_symmDiff_cancel_right _ _) fun W _ => rfl
  rw [flipv, sum_powerset_apply_card]
  simp only [smul_eq_mul]

/-! ## The formula -/

/-- The convolution of the rising factorials. -/
theorem vander (a b o : ℕ) : ∑ j ∈ range (o + 1), o.choose j * (a.ascFactorial j * b.ascFactorial (o - j)) =
    (a + b).ascFactorial o := by
  rw [← Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => o.choose i * (a.ascFactorial i * b.ascFactorial j))]
  induction o with
  | zero => simp
  | succ o ih =>
    have pascal := sum_antidiagonal_choose_succ_mul (R := ℕ) (fun i j => a.ascFactorial i * b.ascFactorial j) o
    simp only [Nat.cast_id] at pascal
    rw [pascal]
    rw [← sum_add_distrib, Nat.ascFactorial_succ, ← ih, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have h := mem_antidiagonal.1 hq
    have c : o.choose q.2 = o.choose q.1 := by
      rw [← h]; exact (Nat.choose_symm_add).symm
    rw [c, Nat.ascFactorial_succ, Nat.ascFactorial_succ, ← h]
    ring

/-- The number of the pairs with a proper colouring of a linear forest. -/
theorem NhT_forest (hF : LinF S) (P : Proper S T) (hT : T ⊆ S) {a : ℕ} (ha : 2 * a + S.card + oddP S = 2 * n) :
    (o1 (arcE S T)).card = a + (Vs S T).card ∧ (o2 (arcE S T)).card + (Vs S T).card = a + oddP S ∧
      (sc (arcE S T)).card = (Vs S T).card := by
  have t := two_T hF P hT
  have c1 := card_o1' P hT
  have c2 := card_o2' P hT
  have d := card_sdiff_add_card_eq_card hT
  exact ⟨by omega, by omega, sc_card hF P hT⟩

theorem forestCount : ForestCount := by
  intro n hn S hF a ha
  have total : ((hp n).filter fun p => ∀ e ∈ S, edg p e.1 e.2).card =
      ∑ T ∈ S.powerset.filter (Proper S), NhT S T := by
    rw [sum_NhT hn, sum_filter_of_ne fun T _ h => proper_of_ne h]
  have vle : ∀ T ∈ S.powerset.filter (Proper S), (Vs S T).card ≤ oddP S := by
    intro T hT
    obtain ⟨h1, P⟩ := mem_filter.1 hT
    rw [oddP_eq]
    exact card_le_card (Vs_sub hF P (mem_powerset.1 h1))
  set o := oddP S with ho
  constructor
  · intro a1
    have val : ∀ T ∈ S.powerset.filter (Proper S), NhT S T =
        (fun j => a * (a - 1 + j).factorial * (a - 1 + (o - j)).factorial) (Vs S T).card := by
      intro T hT
      obtain ⟨h1, P⟩ := mem_filter.1 hT
      have h1 := mem_powerset.1 h1
      obtain ⟨e1, e2, e3⟩ := NhT_forest hF P h1 (ha.trans rfl)
      have le := vle T hT
      have v := count (acyclic hF P h1) (bi S T) (by omega) (by omega)
      unfold NhT
      rw [v, e3]
      dsimp only
      have q1 : (o1 (arcE S T)).card - (Vs S T).card = a := by omega
      have q2 : (o1 (arcE S T)).card - 1 = a - 1 + (Vs S T).card := by omega
      have q3 : (o2 (arcE S T)).card - 1 = a - 1 + (o - (Vs S T).card) := by omega
      rw [q1, q2, q3]
    have sum : ((hp n).filter fun p => ∀ e ∈ S, edg p e.1 e.2).card =
        2 ^ evenP S * (a * (a - 1).factorial * (a - 1).factorial * (a + a).ascFactorial o) := by
      rw [total, sum_congr rfl val,
        sum_proper hF fun j => a * (a - 1 + j).factorial * (a - 1 + (o - j)).factorial, ← ho, ← vander a a o]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have f : ∀ j, (a - 1 + j).factorial = (a - 1).factorial * a.ascFactorial j := fun j => by
        rw [← Nat.factorial_mul_ascFactorial (a - 1) j, Nat.sub_add_cancel a1]
      rw [f, f]
      ring
    have nat : ((hp n).filter fun p => ∀ e ∈ S, edg p e.1 e.2).card * (2 * a - 1).factorial =
        2 ^ evenP S * a.factorial * (a - 1).factorial * (2 * n - S.card - 1).factorial := by
      have e1 : 2 * n - S.card - 1 = 2 * a - 1 + o := by omega
      have e2 : a + a = 2 * a - 1 + 1 := by omega
      rw [sum, e1, ← Nat.factorial_mul_ascFactorial (2 * a - 1) o, ← e2, ← Nat.mul_factorial_pred (n := a) (by omega)]
      ring
    have d : ((2 * a - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [eq_div_iff d]
    exact_mod_cast nat
  · intro a0
    subst a0
    obtain ⟨T0, h0, P0⟩ := exists_proper S hF
    -- there is no path of even length, and there is a path of odd length
    have nofull : ∀ T ∈ S.powerset.filter (Proper S), ¬(o1 (arcE S T) = ∅ ∧ o2 (arcE S T) = ∅) := by
      intro T hT ⟨q1, q2⟩
      obtain ⟨h1, P⟩ := mem_filter.1 hT
      have ac := acyclic hF P (mem_powerset.1 h1)
      have z := (mem_acArcs.1 ac).2 univ fun v _ => by
        rcases side v with ⟨c, rfl⟩ | ⟨s, rfl⟩
        · have : c ∉ o1 (arcE S T) := by rw [q1]; exact notMem_empty _
          rw [mem_o1] at this
          push Not at this
          obtain ⟨w, hw⟩ := this
          exact ⟨w, mem_univ _, hw⟩
        · have : s ∉ o2 (arcE S T) := by rw [q2]; exact notMem_empty _
          rw [mem_o2] at this
          push Not at this
          obtain ⟨w, hw⟩ := this
          exact ⟨w, mem_univ _, hw⟩
      have : lft (⟨0, by omega⟩ : Fin n) ∈ (univ : Finset (Fin (n + n))) := mem_univ _
      rw [z] at this
      exact notMem_empty _ this
    have T0m : T0 ∈ S.powerset.filter (Proper S) := mem_filter.2 ⟨mem_powerset.2 h0, P0⟩
    have o1' : 1 ≤ o := by
      by_contra q
      obtain ⟨e1, e2, -⟩ := NhT_forest hF P0 h0 (ha.trans rfl)
      have le := vle T0 T0m
      exact nofull T0 T0m ⟨card_eq_zero.1 (by omega), card_eq_zero.1 (by omega)⟩
    have noeven : evenP S = 0 := by
      -- choose the colouring with no path from a symbol to a column
      obtain ⟨T, hT, v0⟩ : ∃ T ∈ S.powerset.filter (Proper S), (Vs S T).card = 0 := by
        obtain ⟨img, -⟩ := proper_iff h0 P0
        refine ⟨flip S T0 (Vs S T0), ?_, ?_⟩
        · rw [img]
          refine mem_image_of_mem _ (mem_powerset.2 (filter_subset _ _))
        · rw [Vs_flip hF h0 P0, inter_eq_left.2 (Vs_sub hF P0 h0), symmDiff_self]
          rfl
      obtain ⟨h1, P⟩ := mem_filter.1 hT
      have h1 := mem_powerset.1 h1
      have ac := acyclic hF P h1
      obtain ⟨e1, e2, -⟩ := NhT_forest hF P h1 (ha.trans rfl)
      have q1 : o1 (arcE S T) = ∅ := card_eq_zero.1 (by omega)
      have he := en_spec ac
      -- the ends of the paths are different symbols
      have sink : ∀ C ∈ comps S, ∃ s ∈ o2 (arcE S T), kv S (rgt s) = C := by
        intro C hC
        obtain ⟨e, he', rfl⟩ := mem_image.1 hC
        have k : kv S (en (arcE S T) (lft e.1)) = kap S e := by
          rw [en_kv h1 ac]
          unfold kv kap
          rw [← phi_l, symm_apply_apply]
        rcases side (en (arcE S T) (lft e.1)) with ⟨c, q⟩ | ⟨s, q⟩
        · have : c ∈ o1 (arcE S T) := mem_o1.2 fun w => by rw [← q]; exact he.out _ _
          rw [q1] at this
          exact absurd this (notMem_empty _)
        · exact ⟨s, mem_o2.2 fun w => by rw [← q]; exact he.out _ _, by rw [← q]; exact k⟩
      have le : (comps S).card ≤ (o2 (arcE S T)).card := by
        have e : comps S ⊆ (o2 (arcE S T)).image fun s => kv S (rgt s) := fun C hC => by
          obtain ⟨s, hs, k⟩ := sink C hC
          exact mem_image.2 ⟨s, hs, k⟩
        exact (card_le_card e).trans card_image_le
      have split : (Od S).card + (Ev S).card = (comps S).card := card_filter_add_card_filter_not _
      rw [evenP_eq]
      have := oddP_eq (S := S)
      omega
    have val : ∀ T ∈ S.powerset.filter (Proper S), NhT S T =
        (fun j => if j = 0 ∨ j = o then (o - 1).factorial else 0) (Vs S T).card := by
      intro T hT
      obtain ⟨h1, P⟩ := mem_filter.1 hT
      have h1 := mem_powerset.1 h1
      have ac := acyclic hF P h1
      obtain ⟨e1, e2, e3⟩ := NhT_forest hF P h1 (ha.trans rfl)
      have le := vle T hT
      dsimp only
      by_cases v0 : (Vs S T).card = 0
      · rw [if_pos (.inl v0)]
        have q1 : o1 (arcE S T) = ∅ := card_eq_zero.1 (by omega)
        exact count0 (o - 1) _ ac (bi S T) q1 (by omega)
      by_cases vo : (Vs S T).card = o
      · rw [if_pos (.inr vo)]
        have q2 : o2 (arcE S T) = ∅ := card_eq_zero.1 (by omega)
        have nz : NhT S (S \ T) = NhT S T := NhT_swap h1
        have c1 := card_o1' P h1
        have c2 := card_o2' P h1
        have P' : Proper S (S \ T) := by
          intro x hx y hy ne q
          have h := P x hx y hy ne q
          simp only [mem_sdiff, hx, hy, true_and]
          tauto
        have d1 := card_o1' P' (sdiff_subset (s := S) (t := T))
        have d2 := card_o2' P' (sdiff_subset (s := S) (t := T))
        have e : S \ (S \ T) = T := by rw [sdiff_sdiff_right_self]; exact inf_of_le_right h1
        rw [e] at d2
        have r1 : o1 (arcE S (S \ T)) = ∅ := card_eq_zero.1 (by rw [q2, card_empty] at c2; omega)
        have r2 : (o2 (arcE S (S \ T))).card = o - 1 + 1 := by omega
        rw [← nz]
        exact count0 (o - 1) _ (acyclic hF P' sdiff_subset) (bi _ _) r1 r2
      · rw [if_neg (not_or.2 ⟨v0, vo⟩)]
        have v := count ac (bi S T) (by omega) (by omega)
        have q : (o1 (arcE S T)).card - (sc (arcE S T)).card = 0 := by omega
        unfold NhT
        rw [v, q, zero_mul, zero_mul]
    rw [total, sum_congr rfl val, sum_proper hF fun j => if j = 0 ∨ j = o then (o - 1).factorial else 0, noeven,
      pow_zero, one_mul, ← ho]
    have only : ∑ j ∈ range (o + 1), o.choose j * (if j = 0 ∨ j = o then (o - 1).factorial else 0) =
        ∑ j ∈ ({0, o} : Finset ℕ), (o - 1).factorial := by
      have sub : ({0, o} : Finset ℕ) ⊆ range (o + 1) := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rw [mem_range]
        omega
      rw [← sum_subset sub]
      · refine sum_congr rfl fun j hj => ?_
        rw [mem_insert, mem_singleton] at hj
        rw [if_pos hj]
        rcases hj with rfl | rfl <;> simp
      · intro j _ hj
        rw [mem_insert, mem_singleton] at hj
        rw [if_neg hj, mul_zero]
    rw [only, sum_const, card_pair (by omega), smul_eq_mul]

end

end HamBip.Count
