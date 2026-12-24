module

public import HamiltonDecompositions.HamCount

/-!
# The number of Hamilton cycles which contain a linear forest

For an acyclic graph `H` of maximal degree at most two on `N ≥ 3` vertices, with `k` edges and `2P` vertices of degree
one, `2 #{C ⊇ H} = 2^P (N-k-1)!`. The proof is an induction on `N - 1 - k`: every Hamilton cycle which contains `H` has
exactly one more edge at an end `u` of a path of `H`.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset
open OneFactorizations (regs)
open TwoFactorizations (mem_regs)
open scoped Classical

noncomputable section

namespace Forest

variable {N : ℕ} {H C : SimpleGraph (Fin N)} {u v w : Fin N}

/-- The degree. -/
def dg (H : SimpleGraph (Fin N)) (v : Fin N) : ℕ := (univ.filter (H.Adj v)).card

/-- The number of Hamilton cycles which contain `H`. -/
def cH (H : SimpleGraph (Fin N)) : ℕ := ((hams N).filter fun C => H ≤ C).card

/-- The vertices of degree `d`. -/
def V (H : SimpleGraph (Fin N)) (d : ℕ) : Finset (Fin N) := univ.filter fun v => dg H v = d

theorem mem_V {d : ℕ} : v ∈ V H d ↔ dg H v = d := by simp [V]

theorem dg_ham (hC : C ∈ hams N) (v : Fin N) : dg C v = 2 := mem_regs.1 (hams_sub hC) v

theorem dg_mono (h : H ≤ C) (v : Fin N) : dg H v ≤ dg C v :=
  card_le_card fun w hw => mem_filter.2 ⟨mem_univ _, h (mem_filter.1 hw).2⟩

theorem dg_pos : 0 < dg H v ↔ ∃ w, H.Adj v w := by
  unfold dg
  rw [card_pos]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, (mem_filter.1 hw).2⟩, fun ⟨w, hw⟩ => ⟨w, mem_filter.2 ⟨mem_univ _, hw⟩⟩⟩

/-- If the degrees at `v` are the same, the neighbours are the same. -/
theorem adj_of_dg (h : H ≤ C) (hd : dg C v ≤ dg H v) (hw : C.Adj v w) : H.Adj v w := by
  have hs : univ.filter (H.Adj v) ⊆ univ.filter (C.Adj v) := fun w hw =>
    mem_filter.2 ⟨mem_univ _, h (mem_filter.1 hw).2⟩
  have he := eq_of_subset_of_card_le hs hd
  have : w ∈ univ.filter (H.Adj v) := by rw [he]; exact mem_filter.2 ⟨mem_univ _, hw⟩
  exact (mem_filter.1 this).2

theorem counts (h2 : ∀ v, dg H v ≤ 2) : (V H 0).card + (V H 1).card + (V H 2).card = N ∧
    ∑ v, dg H v = (V H 1).card + 2 * (V H 2).card := by
  have e : ∀ v, (if dg H v = 0 then 1 else 0) + (if dg H v = 1 then 1 else 0) + (if dg H v = 2 then 1 else 0) = 1 ∧
      dg H v = (if dg H v = 1 then 1 else 0) + 2 * (if dg H v = 2 then 1 else 0) := by
    intro v; have := h2 v; interval_cases dg H v <;> simp
  constructor
  · unfold V
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib, sum_congr rfl fun v _ => (e v).1]
    simp
  · unfold V
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => (e v).2

/-- An acyclic graph has no set of vertices with two neighbours each inside the set. -/
theorem no_core (hac : H.IsAcyclic) (T : Finset (Fin N)) (hT : T.Nonempty)
    (h : ∀ v ∈ T, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ H.Adj v a ∧ H.Adj v b) : False := by
  have hi := hac.induce (T : Set (Fin N))
  have : Nonempty (T : Set (Fin N)) := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  have h5 := hi.ncard_edgeSet_add_one_le_card
  have hdeg : ∀ x : (T : Set (Fin N)), 2 ≤ (H.induce (T : Set (Fin N))).degree x := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := h x hx
    have hne : (⟨a, ha⟩ : (T : Set (Fin N))) ≠ ⟨b, hb⟩ := fun e => hab (congrArg Subtype.val e)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_pair hne]
    refine card_le_card fun z hz => ?_
    rw [mem_insert, mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj]
    rcases hz with rfl | rfl <;> assumption
  have h6 := (H.induce (T : Set (Fin N))).sum_degrees_eq_twice_card_edges
  have h7 : 2 * Fintype.card (T : Set (Fin N)) ≤ ∑ x, (H.induce (T : Set (Fin N))).degree x := by
    rw [mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun x _ => hdeg x
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at h5
  omega

/-- The component of a vertex, as a finset. -/
def comp (H : SimpleGraph (Fin N)) (u : Fin N) : Finset (Fin N) := univ.filter fun w => H.Reachable u w

theorem mem_comp : w ∈ comp H u ↔ H.Reachable u w := by simp [comp]

/-- **The component of an end `u` of a path has exactly two vertices of degree one.** -/
theorem card_ends_comp (hac : H.IsAcyclic) (h2 : ∀ v, dg H v ≤ 2) (hu : dg H u = 1) :
    ((comp H u).filter fun w => dg H w = 1).card = 2 := by
  set K := comp H u with hK
  have huK : u ∈ K := mem_comp.2 (SimpleGraph.Reachable.refl u)
  have hcl : ∀ v ∈ K, ∀ w, H.Adj v w → w ∈ K := fun v hv w hw => mem_comp.2 ((mem_comp.1 hv).trans hw.reachable)
  set G := H.induce (K : Set (Fin N)) with hG
  have hdeg : ∀ x : (K : Set (Fin N)), G.degree x = dg H x.1 := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ K := hx
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold dg
    refine card_bij (fun y _ => y.1) (fun y hy => ?_) (fun y _ y' _ e => Subtype.ext e) (fun w hw => ?_)
    · rw [SimpleGraph.mem_neighborFinset, hG, SimpleGraph.comap_adj] at hy
      exact mem_filter.2 ⟨mem_univ _, hy⟩
    · have hw := (mem_filter.1 hw).2
      exact ⟨⟨w, hcl x hx' w hw⟩, by rw [SimpleGraph.mem_neighborFinset, hG, SimpleGraph.comap_adj]; exact hw, rfl⟩
  have hconn : G.Connected := by
    have hall : ∀ v (hv : v ∈ K), G.Reachable ⟨u, huK⟩ ⟨v, hv⟩ := by
      intro v hv
      obtain ⟨p⟩ := mem_comp.1 hv
      have : ∀ (a b : Fin N) (p : H.Walk a b) (ha : a ∈ K) (hb : b ∈ K), G.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b p
        induction p with
        | nil => intro _ _; exact SimpleGraph.Reachable.refl _
        | cons hab _ ih =>
          intro ha hb
          have hm := hcl _ ha _ hab
          refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih hm hb)
          exact hab
      exact this u v p huK hv
    have : Nonempty (K : Set (Fin N)) := ⟨⟨u, huK⟩⟩
    exact ⟨fun a b => (hall a.1 a.2).symm.trans (hall b.1 b.2)⟩
  have htree : G.IsTree := ⟨hconn, hac.induce _⟩
  have h5 := htree.card_edgeFinset
  have h6 := G.sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl fun x _ => hdeg x] at h6
  have h7 : ∑ x : (K : Set (Fin N)), dg H x.1 = ∑ x ∈ K, dg H x := by
    rw [← sum_coe_sort K]; rfl
  have hcard : Fintype.card (K : Set (Fin N)) = K.card := by simp
  -- every vertex of the component has a positive degree
  have hpos : ∀ v ∈ K, 1 ≤ dg H v := by
    intro v hv
    by_cases e : v = u
    · rw [e, hu]
    · obtain ⟨p⟩ := (mem_comp.1 hv).symm
      cases p with
      | nil => exact absurd rfl e
      | cons h _ => exact dg_pos.2 ⟨_, h⟩
  have h8 : ∑ x ∈ K, dg H x + (K.filter fun w => dg H w = 1).card = 2 * K.card := by
    rw [card_filter, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    have h1 := hpos x hx
    have h3 := h2 x
    interval_cases dg H x <;> simp
  omega

theorem dg_add {G : SimpleGraph (Fin N)}
    (hG : ∀ a b, G.Adj a b ↔ H.Adj a b ∨ ((a = u ∧ b = w ∨ a = w ∧ b = u) ∧ a ≠ b)) (huw : u ≠ w) (hn : ¬H.Adj u w)
    (v : Fin N) : dg G v = dg H v + if v = u ∨ v = w then 1 else 0 := by
  unfold dg
  by_cases h1 : v = u
  · subst h1
    rw [if_pos (Or.inl rfl), ← card_insert_of_notMem (s := univ.filter (H.Adj v)) (a := w) (by simpa using hn)]
    refine congrArg card (ext fun z => ?_)
    rw [mem_filter, mem_insert, mem_filter, hG]
    constructor
    · rintro ⟨_, h | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩⟩
      exacts [Or.inr ⟨mem_univ _, h⟩, Or.inl h, absurd h huw]
    · rintro (h | ⟨_, h⟩)
      · exact ⟨mem_univ _, Or.inr ⟨Or.inl ⟨rfl, h⟩, by rw [h]; exact huw⟩⟩
      · exact ⟨mem_univ _, Or.inl h⟩
  by_cases h2 : v = w
  · subst h2
    have hn' : u ∉ univ.filter (H.Adj v) := fun h => hn (mem_filter.1 h).2.symm
    rw [if_pos (Or.inr rfl), ← card_insert_of_notMem hn']
    refine congrArg card (ext fun z => ?_)
    rw [mem_filter, mem_insert, mem_filter, hG]
    constructor
    · rintro ⟨_, h | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩⟩
      exacts [Or.inr ⟨mem_univ _, h⟩, absurd h.symm huw, Or.inl h]
    · rintro (h | ⟨_, h⟩)
      · exact ⟨mem_univ _, Or.inr ⟨Or.inr ⟨rfl, h⟩, by rw [h]; exact huw.symm⟩⟩
      · exact ⟨mem_univ _, Or.inl h⟩
  · rw [if_neg (by simp [h1, h2]), add_zero]
    refine congrArg card (ext fun z => ?_)
    rw [mem_filter, mem_filter, hG]
    constructor
    · rintro ⟨_, h | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩⟩
      exacts [⟨mem_univ _, h⟩, absurd h h1, absurd h h2]
    · exact fun h => ⟨h.1, Or.inl h.2⟩

/-- The degrees after the addition of an edge. -/
theorem dg_edge (huw : u ≠ w) (hn : ¬H.Adj u w) (v : Fin N) :
    dg (H ⊔ SimpleGraph.edge u w) v = dg H v + if v = u ∨ v = w then 1 else 0 :=
  dg_add (fun a b => by rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]) huw hn v

theorem edge_le (huw : u ≠ w) : H ⊔ SimpleGraph.edge u w ≤ C ↔ H ≤ C ∧ C.Adj u w := by
  constructor
  · intro h
    exact ⟨le_sup_left.trans h, h (Or.inr (SimpleGraph.edge_adj .. |>.2 ⟨Or.inl ⟨rfl, rfl⟩, huw⟩))⟩
  · rintro ⟨h1, h2⟩
    refine sup_le h1 fun a b hab => ?_
    rcases (SimpleGraph.edge_adj ..).1 hab with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    exacts [h2, h2.symm]

/-- Every Hamilton cycle which contains `H` has one more edge at `u`. -/
theorem cH_eq_sum (hu : dg H u = 1) :
    cH H = ∑ w ∈ univ.filter (fun w => w ≠ u ∧ ¬H.Adj u w), cH (H ⊔ SimpleGraph.edge u w) := by
  have h1 : ∀ C ∈ (hams N).filter (fun C => H ≤ C),
      (univ.filter fun w => (w ≠ u ∧ ¬H.Adj u w) ∧ C.Adj u w).card = 1 := by
    intro C hC
    obtain ⟨hC, hle⟩ := mem_filter.1 hC
    have e : (univ.filter fun w => (w ≠ u ∧ ¬H.Adj u w) ∧ C.Adj u w) = univ.filter (C.Adj u) \ univ.filter (H.Adj u) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_sdiff]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.ne', h.2⟩, h.1⟩⟩
    have hs : univ.filter (H.Adj u) ⊆ univ.filter (C.Adj u) := fun w hw =>
      mem_filter.2 ⟨mem_univ _, hle (mem_filter.1 hw).2⟩
    rw [e, card_sdiff_of_subset hs]
    have a1 := dg_ham hC u
    unfold dg at a1 hu
    omega
  have h2 : cH H = ∑ C ∈ (hams N).filter (fun C => H ≤ C), (univ.filter fun w => (w ≠ u ∧ ¬H.Adj u w) ∧ C.Adj u w).card := by
    rw [sum_congr rfl h1]; simp [cH]
  rw [h2]
  simp only [card_filter]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  split
  · rename_i h
    unfold cH
    rw [card_filter, sum_filter]
    refine sum_congr rfl fun C _ => ?_
    by_cases a : H ≤ C <;> by_cases b : C.Adj u w <;> simp [a, b, h, edge_le h.1.symm]
  · rename_i h
    exact sum_eq_zero fun C _ => if_neg fun h' => h h'.1

/-- A Hamilton cycle has no shorter cycle: no Hamilton cycle joins the two ends of a path of `H`. -/
theorem cH_reach (hac : H.IsAcyclic) (h2 : ∀ v, dg H v ≤ 2) (hu : dg H u = 1) (hwu : w ≠ u) (hr : H.Reachable u w)
    (hn : ¬H.Adj u w) (hsum : ∑ v, dg H v + 2 < 2 * N) : cH (H ⊔ SimpleGraph.edge u w) = 0 := by
  by_contra h0
  obtain ⟨C, hC⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
  obtain ⟨hC, hle⟩ := mem_filter.1 hC
  have hde := dg_edge (H := H) hwu.symm hn
  -- `w` is the other end
  have hw1 : dg H w = 1 := by
    have h3 := dg_mono hle w
    rw [hde, dg_ham hC, if_pos (Or.inr rfl)] at h3
    obtain ⟨p⟩ := hr.symm
    cases p with
    | nil => exact absurd rfl hwu
    | cons h _ => have := dg_pos.2 ⟨_, h⟩; omega
  have hends := card_ends_comp hac h2 hu
  have hset : (comp H u).filter (fun w => dg H w = 1) = {u, w} := by
    symm
    refine eq_of_subset_of_card_le ?_ (by rw [hends, card_pair hwu.symm])
    intro z hz
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.2 ⟨mem_comp.2 (SimpleGraph.Reachable.refl _), hu⟩
    · exact mem_filter.2 ⟨mem_comp.2 hr, hw1⟩
  -- the component is stable by `C`
  have hstab : ∀ v ∈ comp H u, ∀ z, C.Adj v z → z ∈ comp H u := by
    intro v hv z hz
    have hd : dg C v ≤ dg (H ⊔ SimpleGraph.edge u w) v := by
      rw [dg_ham hC, hde]
      by_cases e : v = u ∨ v = w
      · rw [if_pos e]
        rcases e with rfl | rfl <;> omega
      · rw [if_neg e]
        have h3 : dg H v ≠ 1 := by
          intro h3
          have : v ∈ (comp H u).filter (fun w => dg H w = 1) := mem_filter.2 ⟨hv, h3⟩
          rw [hset] at this
          exact e (by simpa using this)
        have h4 : 0 < dg H v := by
          obtain ⟨p⟩ := (mem_comp.1 hv).symm
          cases p with
          | nil => exact absurd (Or.inl rfl) e
          | cons h _ => exact dg_pos.2 ⟨_, h⟩
        omega
    rcases adj_of_dg hle hd hz with h | h
    · exact mem_comp.2 ((mem_comp.1 hv).trans h.reachable)
    · rcases (SimpleGraph.edge_adj ..).1 h with ⟨⟨_, rfl⟩ | ⟨_, rfl⟩, _⟩
      · exact mem_comp.2 hr
      · exact mem_comp.2 (SimpleGraph.Reachable.refl _)
  have hall : ∀ v, v ∈ comp H u := by
    intro v
    obtain ⟨p⟩ := (mem_hams.1 hC).2.preconnected u v
    have : ∀ (a b : Fin N), C.Walk a b → a ∈ comp H u → b ∈ comp H u := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (hstab _ ha _ h)
    exact this u v p (mem_comp.2 (SimpleGraph.Reachable.refl _))
  have hV1 : (V H 1).card = 2 := by
    rw [← hends]
    refine congrArg card (ext fun v => ?_)
    rw [mem_V, mem_filter]
    exact ⟨fun h => ⟨hall v, h⟩, fun h => h.2⟩
  have hV0 : (V H 0).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv
    rw [mem_V] at hv
    have hvu : v ≠ u := by rintro rfl; omega
    obtain ⟨p⟩ := (mem_comp.1 (hall v)).symm
    cases p with
    | nil => exact hvu rfl
    | cons h _ => have := dg_pos.2 ⟨_, h⟩; omega
  obtain ⟨c1, c2⟩ := counts h2
  omega

/-- A graph contained in a Hamilton cycle, with degrees equal to two, is this cycle. -/
theorem eq_of_le (h : H ≤ C) (hC : C ∈ hams N) (hd : ∀ v, dg H v = 2) : H = C := by
  refine le_antisymm h fun v w hvw => adj_of_dg h ?_ hvw
  rw [dg_ham hC, hd]

/-- The last edge. -/
theorem base (hN : 3 ≤ N) (hac : H.IsAcyclic) (h2 : ∀ v, dg H v ≤ 2) (hsum : ∑ v, dg H v + 2 = 2 * N) :
    (V H 1).card = 2 ∧ cH H = 1 := by
  obtain ⟨c1, c2⟩ := counts h2
  have hne : ∃ u, dg H u = 1 := by
    by_contra hc
    push Not at hc
    have h1 : (V H 1).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv; exact hc v (mem_V.1 hv)
    have hT : (V H 2).Nonempty := card_pos.1 (by omega)
    refine no_core hac (V H 2) hT fun v hv => ?_
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (mem_V.1 hv)
    have ha : H.Adj v a := by
      have : a ∈ univ.filter (H.Adj v) := by rw [he]; simp
      exact (mem_filter.1 this).2
    have hb : H.Adj v b := by
      have : b ∈ univ.filter (H.Adj v) := by rw [he]; simp
      exact (mem_filter.1 this).2
    have key : ∀ x, H.Adj v x → x ∈ V H 2 := by
      intro x hx
      have h3 := dg_pos.2 ⟨_, hx.symm⟩
      have h4 := h2 x
      have h5 := hc x
      exact mem_V.2 (by omega)
    exact ⟨a, key a ha, b, key b hb, hab, ha, hb⟩
  obtain ⟨u, hu⟩ := hne
  have hends := card_ends_comp hac h2 hu
  have hsub : (comp H u).filter (fun w => dg H w = 1) ⊆ V H 1 := fun w hw => mem_V.2 (mem_filter.1 hw).2
  have h3 := card_le_card hsub
  have hV1 : (V H 1).card = 2 := by omega
  refine ⟨hV1, ?_⟩
  have hset := eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨w, hw, hwu⟩ : ∃ w ∈ V H 1, w ≠ u := by
    by_contra hc
    push Not at hc
    have : V H 1 ⊆ {u} := fun z hz => mem_singleton.2 (hc z hz)
    have := card_le_card this
    rw [card_singleton] at this
    omega
  have hV1' : V H 1 = {u, w} := by
    symm
    refine eq_of_subset_of_card_le ?_ (by rw [hV1, card_pair hwu.symm])
    intro z hz
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [mem_V.2 hu, hw]
  have hreach : H.Reachable u w := by
    rw [← hset] at hw; exact mem_comp.1 (mem_filter.1 hw).1
  have hw1 := mem_V.1 hw
  have hV0 : ∀ v, dg H v ≠ 0 := by
    intro v hv
    have : 0 < (V H 0).card := card_pos.2 ⟨v, mem_V.2 hv⟩
    omega
  have hdeg2 : ∀ v, v ≠ u → v ≠ w → dg H v = 2 := by
    intro v h1 h3
    have a1 := hV0 v
    have a2 := h2 v
    have a3 : dg H v ≠ 1 := by
      intro h4
      have : v ∈ V H 1 := mem_V.2 h4
      rw [hV1', mem_insert, mem_singleton] at this
      tauto
    omega
  -- the graph is connected
  have hall : ∀ v, H.Reachable u v := by
    -- otherwise the other vertices have two neighbours each among themselves
    by_contra hc
    push Not at hc
    obtain ⟨v, hv⟩ := hc
    refine no_core hac (univ.filter fun z => ¬H.Reachable u z) ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩⟩ fun z hz => ?_
    have hz := (mem_filter.1 hz).2
    have hzd := hdeg2 z (fun e => hz (e ▸ SimpleGraph.Reachable.refl _)) (fun e => hz (e ▸ hreach))
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 hzd
    have key : ∀ x ∈ ({a, b} : Finset (Fin N)), H.Adj z x ∧ x ∈ univ.filter fun z => ¬H.Reachable u z := by
      intro x hx
      rw [← he] at hx
      have hx := (mem_filter.1 hx).2
      exact ⟨hx, mem_filter.2 ⟨mem_univ _, fun h => hz (h.trans hx.symm.reachable)⟩⟩
    exact ⟨a, (key a (by simp)).2, b, (key b (by simp)).2, hab, (key a (by simp)).1, (key b (by simp)).1⟩
  have hn : ¬H.Adj u w := by
    intro h
    have hstab : ∀ v ∈ ({u, w} : Finset (Fin N)), ∀ z, H.Adj v z → z ∈ ({u, w} : Finset (Fin N)) := by
      intro v hv z hz
      have one : ∀ a b c, dg H a = 1 → H.Adj a b → H.Adj a c → b = c := fun a b c ha h1 h3 =>
        card_le_one.1 ha.le _ (mem_filter.2 ⟨mem_univ _, h1⟩) _ (mem_filter.2 ⟨mem_univ _, h3⟩)
      rw [mem_insert, mem_singleton] at hv ⊢
      rcases hv with rfl | rfl
      · exact Or.inr (one _ _ _ hu hz h)
      · exact Or.inl (one _ _ _ hw1 hz h.symm)
    have h3 : (univ : Finset (Fin N)) ⊆ {u, w} := by
      intro v _
      obtain ⟨p⟩ := hall v
      have : ∀ (a b : Fin N), H.Walk a b → a ∈ ({u, w} : Finset (Fin N)) → b ∈ ({u, w} : Finset (Fin N)) := by
        intro a b p
        induction p with
        | nil => exact id
        | cons h _ ih => exact fun ha => ih (hstab _ ha _ h)
      exact this u v p (by simp)
    have := (card_le_card h3).trans card_le_two
    rw [card_univ, Fintype.card_fin] at this
    omega
  have hde := dg_edge (H := H) hwu.symm hn
  have hreg : ∀ v, dg (H ⊔ SimpleGraph.edge u w) v = 2 := by
    intro v
    rw [hde]
    by_cases e1 : v = u
    · rw [e1, hu]; simp
    by_cases e2 : v = w
    · rw [e2, hw1]; simp
    rw [hdeg2 v e1 e2, if_neg (by simp [e1, e2])]
  have hmem : H ⊔ SimpleGraph.edge u w ∈ hams N := by
    refine mem_hams.2 ⟨mem_regs.2 hreg, ?_⟩
    have : Nonempty (Fin N) := ⟨u⟩
    exact ⟨fun a b => ((hall a).symm.trans (hall b)).mono le_sup_left⟩
  unfold cH
  rw [card_eq_one]
  refine ⟨H ⊔ SimpleGraph.edge u w, ?_⟩
  ext C
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hC, hle⟩
    -- the missing edge at `u`
    have hCu : C.Adj u w := by
      obtain ⟨z, hz, hz'⟩ : ∃ z, C.Adj u z ∧ ¬H.Adj u z := by
        by_contra hc
        push Not at hc
        have : dg C u ≤ dg H u := card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, hc z (mem_filter.1 hz).2⟩
        rw [dg_ham hC, hu] at this
        omega
      have hzd : dg H z ≠ 2 := by
        intro h4
        exact hz' (adj_of_dg hle (by rw [dg_ham hC, h4]) hz.symm).symm
      have : z = w := by
        by_contra e
        exact hzd (hdeg2 z hz.ne' e)
      rwa [this] at hz
    exact (eq_of_le ((edge_le hwu.symm).2 ⟨hle, hCu⟩) hC hreg).symm
  · rintro rfl
    exact ⟨hmem, le_sup_left⟩

/-- **The number of Hamilton cycles which contain a linear forest.** -/
theorem card_forest (hN : 3 ≤ N) : ∀ (r k P : ℕ) (H : SimpleGraph (Fin N)), H.IsAcyclic → (∀ v, dg H v ≤ 2) →
    ∑ v, dg H v = 2 * k → k + r + 1 = N → (V H 1).card = 2 * P → 2 * cH H = 2 ^ P * r.factorial := by
  intro r
  induction r with
  | zero =>
    intro k P H hac h2 hs hk hP
    obtain ⟨h3, h4⟩ := base hN hac h2 (by omega)
    have : P = 1 := by omega
    rw [h4, this]; rfl
  | succ r ih =>
    intro k P H hac h2 hs hk hP
    obtain ⟨c1, c2⟩ := counts h2
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · -- no edge
      subst h0
      have hV1 : ∀ v, dg H v ≠ 1 := by
        intro v hv
        have : 0 < (V H 1).card := card_pos.2 ⟨v, mem_V.2 hv⟩
        omega
      have hV2 : (V H 2).card = 0 := by
        by_contra hc
        refine no_core hac (V H 2) (card_pos.1 (Nat.pos_of_ne_zero hc)) fun v hv => ?_
        obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (mem_V.1 hv)
        have key : ∀ x ∈ ({a, b} : Finset (Fin N)), H.Adj v x ∧ x ∈ V H 2 := by
          intro x hx
          rw [← he] at hx
          have hx := (mem_filter.1 hx).2
          have h3 := dg_pos.2 ⟨_, hx.symm⟩
          have h4 := h2 x
          have h5 := hV1 x
          exact ⟨hx, mem_V.2 (by omega)⟩
        exact ⟨a, (key a (by simp)).2, b, (key b (by simp)).2, hab, (key a (by simp)).1, (key b (by simp)).1⟩
      have hbot : H = ⊥ := by
        ext a b
        refine ⟨fun h => ?_, fun h => absurd h (by simp)⟩
        have h3 := dg_pos.2 ⟨_, h⟩
        have h4 := h2 a
        have h5 := hV1 a
        have : 0 < (V H 2).card := card_pos.2 ⟨a, mem_V.2 (by omega)⟩
        omega
      have : cH H = (hams N).card := by
        unfold cH; rw [hbot, filter_true_of_mem fun _ _ => bot_le]
      rw [this, hamCount N hN, pow_zero, one_mul, show N - 1 = r + 1 by omega]
    · obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < (V H 1).card)
      have hu := mem_V.1 hu
      have hends := card_ends_comp hac h2 hu
      rw [cH_eq_sum hu, mul_sum]
      -- the value of each term
      have hterm : ∀ w ∈ univ.filter (fun w => w ≠ u ∧ ¬H.Adj u w), 2 * cH (H ⊔ SimpleGraph.edge u w) =
          (if dg H w = 0 then 2 * (2 ^ (P - 1) * r.factorial) else 0) +
            if dg H w = 1 ∧ ¬H.Reachable u w then 2 ^ (P - 1) * r.factorial else 0 := by
        intro w hw
        obtain ⟨hwu, hn⟩ := (mem_filter.1 hw).2
        have hde := dg_edge (H := H) hwu.symm hn
        by_cases hd2 : dg H w = 2
        · have : cH (H ⊔ SimpleGraph.edge u w) = 0 := by
            unfold cH
            rw [card_eq_zero, filter_eq_empty_iff]
            intro C hC hle
            have := dg_mono hle w
            rw [hde, dg_ham hC, if_pos (Or.inr rfl)] at this
            omega
          rw [this]; simp [hd2]
        by_cases hr : H.Reachable u w
        · have h3 := cH_reach hac h2 hu hwu hr hn (by omega)
          have h4 : dg H w ≠ 0 := by
            obtain ⟨p⟩ := hr.symm
            cases p with
            | nil => exact absurd rfl hwu
            | cons h _ => have := dg_pos.2 ⟨_, h⟩; omega
          rw [h3]; simp [hr, h4]
        have hac' : (H ⊔ SimpleGraph.edge u w).IsAcyclic := hac.sup_edge_of_not_reachable hr
        have h2' : ∀ v, dg (H ⊔ SimpleGraph.edge u w) v ≤ 2 := by
          intro v
          rw [hde]
          split
          · rename_i h
            rcases h with rfl | rfl
            · omega
            · have := h2 v; omega
          · exact h2 v
        have hs' : ∑ v, dg (H ⊔ SimpleGraph.edge u w) v = 2 * (k + 1) := by
          rw [sum_congr rfl fun v _ => hde v, sum_add_distrib, hs, ← card_filter]
          have : (univ.filter fun v => v = u ∨ v = w) = {u, w} := by ext v; simp
          rw [this, card_pair hwu.symm]; ring
        by_cases hd0 : dg H w = 0
        · have hV : (V (H ⊔ SimpleGraph.edge u w) 1).card = 2 * P := by
            have : V (H ⊔ SimpleGraph.edge u w) 1 = insert w ((V H 1).erase u) := by
              ext v
              rw [mem_V, hde, mem_insert, mem_erase, mem_V]
              by_cases e1 : v = u
              · subst e1; simp [hu, hwu.symm]
              by_cases e2 : v = w
              · subst e2; simp [hd0]
              · simp [e1, e2]
            rw [this, card_insert_of_notMem (by rw [mem_erase, mem_V]; omega), card_erase_of_mem (mem_V.2 hu)]
            omega
          rw [ih (k + 1) P _ hac' h2' hs' (by omega) hV, if_pos hd0, if_neg (by omega), add_zero]
          obtain ⟨q, rfl⟩ : ∃ q, P = q + 1 := ⟨P - 1, by omega⟩
          rw [Nat.add_sub_cancel, pow_succ]; ring
        · have hd1 : dg H w = 1 := by have := h2 w; omega
          have hV : (V (H ⊔ SimpleGraph.edge u w) 1).card = 2 * (P - 1) := by
            have : V (H ⊔ SimpleGraph.edge u w) 1 = ((V H 1).erase u).erase w := by
              ext v
              rw [mem_V, hde, mem_erase, mem_erase, mem_V]
              by_cases e1 : v = u
              · subst e1; simp [hu]
              by_cases e2 : v = w
              · subst e2; simp [hd1]
              · simp [e1, e2]
            rw [this, card_erase_of_mem (mem_erase.2 ⟨hwu, mem_V.2 hd1⟩), card_erase_of_mem (mem_V.2 hu)]
            omega
          rw [ih (k + 1) (P - 1) _ hac' h2' hs' (by omega) hV, if_neg hd0, if_pos ⟨hd1, hr⟩, zero_add]
      rw [sum_congr rfl hterm, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      have n0 : ((univ.filter fun w => w ≠ u ∧ ¬H.Adj u w).filter fun w => dg H w = 0).card = (V H 0).card := by
        refine congrArg card (ext fun w => ?_)
        rw [mem_filter, mem_filter, mem_V]
        refine ⟨fun h => h.2, fun h => ⟨⟨mem_univ _, ?_, ?_⟩, h⟩⟩
        · rintro rfl; omega
        · intro h3; have := dg_pos.2 ⟨_, h3.symm⟩; omega
      have n1 : ((univ.filter fun w => w ≠ u ∧ ¬H.Adj u w).filter fun w => dg H w = 1 ∧ ¬H.Reachable u w).card + 2 =
          (V H 1).card := by
        rw [← hends, ← card_union_of_disjoint]
        · refine congrArg card (ext fun w => ?_)
          rw [mem_union, mem_filter, mem_filter, mem_filter, mem_V, mem_comp]
          constructor
          · rintro (h | h)
            exacts [h.2.1, h.2]
          · intro h
            by_cases hr : H.Reachable u w
            · exact Or.inr ⟨hr, h⟩
            · refine Or.inl ⟨⟨mem_univ _, ?_, fun h3 => hr h3.reachable⟩, h, hr⟩
              rintro rfl; exact hr (SimpleGraph.Reachable.refl _)
        · rw [Finset.disjoint_left]
          intro w h1 h3
          exact (mem_filter.1 h1).2.2 (mem_comp.1 (mem_filter.1 h3).1)
      rw [n0]
      set y := ((univ.filter fun w => w ≠ u ∧ ¬H.Adj u w).filter fun w => dg H w = 1 ∧ ¬H.Reachable u w).card with hy
      obtain ⟨q, rfl⟩ : ∃ q, P = q + 1 := ⟨P - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
      have e1 : y = 2 * q := by omega
      have e2 : (V H 0).card + q = r + 1 := by omega
      rw [e1, ← e2]
      ring

end Forest

end

end HamiltonDecompositions
