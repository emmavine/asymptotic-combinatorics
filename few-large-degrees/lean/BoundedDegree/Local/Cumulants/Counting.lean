module

public import BoundedDegree.Local.Cumulants.Analytic

@[expose] public section

/-!
# Counting the placements of a connected pattern, and (R3)
-/

namespace BoundedDegree.Local

open Finset BoundedDegree.Cum BoundedDegree
open scoped Classical

noncomputable section

/-- Every non-empty set of vertices closed under the links is everything. -/
def Conn {I V : Type*} (s0 s1 : I → V) : Prop :=
  ∀ P : V → Prop, (∀ i, P (s0 i) ↔ P (s1 i)) → (∃ u, P u) → ∀ u, P u

section Count

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] {N j : ℕ}

/-- A spanning tree bounds the number of placements. -/
theorem count_le (G : SimpleGraph (Fin N)) (hG : IsRegular G j) (adj : I → Prop) [DecidablePred adj]
    (s0 s1 : I → V) (hc : Conn s0 s1) [Nonempty V] :
    ∃ ca cc : ℕ, ca + cc + 1 = Fintype.card V ∧ ca ≤ (univ.filter adj).card
      ∧ cc ≤ (univ.filter fun i => ¬adj i).card
      ∧ (univ.filter fun f : V → Fin N => ∀ i, adj i → G.Adj (f (s0 i)) (f (s1 i))).card
          ≤ N * j ^ ca * N ^ cc := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hV : 0 < Fintype.card V := Fintype.card_pos
    -- no placement at all
    have h0 : (univ.filter fun f : V → Fin 0 => ∀ i, adj i → G.Adj (f (s0 i)) (f (s1 i))) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro f _
      exact (f (Classical.arbitrary V)).elim0
    obtain ⟨u0⟩ := ‹Nonempty V›
    have grow : ∀ k, k < Fintype.card V → ∃ A : Finset V, ∃ E : Finset I, A.card = k + 1
        ∧ (∀ i ∈ E, s0 i ∈ A ∧ s1 i ∈ A) ∧ (E.filter adj).card + (E.filter fun i => ¬adj i).card = k := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨{u0}, ∅, by simp, by simp, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨A, E, hA, hE, hk'⟩ := ih (by omega)
        have hex : ∃ i, ¬(s0 i ∈ A ↔ s1 i ∈ A) := by
          by_contra h
          push Not at h
          have hne : A.Nonempty := card_pos.1 (by omega)
          have := hc (· ∈ A) h hne
          have hAu : A = univ := eq_univ_of_forall this
          rw [hAu, card_univ] at hA
          omega
        obtain ⟨i, hi⟩ := hex
        have hiE : i ∉ E := fun h => hi (iff_of_true (hE i h).1 (hE i h).2)
        obtain ⟨w, hw, hwA, hend⟩ : ∃ w, w ∉ A ∧ (w = s0 i ∨ w = s1 i)
            ∧ (s0 i ∈ insert w A ∧ s1 i ∈ insert w A) := by
          by_cases h0 : s0 i ∈ A
          · have h1 : s1 i ∉ A := fun h => hi (iff_of_true h0 h)
            exact ⟨s1 i, h1, Or.inr rfl, mem_insert_of_mem h0, mem_insert_self _ _⟩
          · have h1 : s1 i ∈ A := by
              by_contra h
              exact hi (iff_of_false h0 h)
            exact ⟨s0 i, h0, Or.inl rfl, mem_insert_self _ _, mem_insert_of_mem h1⟩
        refine ⟨insert w A, insert i E, by rw [card_insert_of_notMem hw, hA], fun k hk => ?_, ?_⟩
        · rcases mem_insert.1 hk with rfl | hk
          · exact hend
          · exact ⟨mem_insert_of_mem (hE k hk).1, mem_insert_of_mem (hE k hk).2⟩
        · rw [filter_insert, filter_insert]
          by_cases ha : adj i
          · rw [if_pos ha, if_neg (not_not_intro ha),
              card_insert_of_notMem fun h => hiE (mem_filter.1 h).1]
            omega
          · rw [if_neg ha, if_pos ha, card_insert_of_notMem fun h => hiE (mem_filter.1 h).1]
            omega
    have hV1 : Fintype.card V - 1 < Fintype.card V := by omega
    obtain ⟨A, E, _, _, hk⟩ := grow _ hV1
    refine ⟨(E.filter adj).card, (E.filter fun i => ¬adj i).card, by omega,
      card_le_card (filter_subset_filter _ (subset_univ _)),
      card_le_card (filter_subset_filter _ (subset_univ _)), ?_⟩
    rw [h0, card_empty]
    exact Nat.zero_le _
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨u0⟩ := ‹Nonempty V›
  set C : Finset V → Finset I → Finset (V → Fin N) := fun A E =>
    univ.filter fun f => (∀ u ∉ A, f u = 0) ∧ ∀ i ∈ E, adj i → G.Adj (f (s0 i)) (f (s1 i)) with hC
  have grow : ∀ k, k < Fintype.card V → ∃ A : Finset V, ∃ E : Finset I, A.card = k + 1
      ∧ (∀ i ∈ E, s0 i ∈ A ∧ s1 i ∈ A) ∧ (E.filter adj).card + (E.filter fun i => ¬adj i).card = k
      ∧ (C A E).card ≤ N * j ^ (E.filter adj).card * N ^ (E.filter fun i => ¬adj i).card := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{u0}, ∅, by simp, by simp, by simp, ?_⟩
      simp only [filter_empty, card_empty, pow_zero, mul_one]
      have hmap : (C {u0} ∅).card ≤ (univ : Finset (Fin N)).card := by
        refine card_le_card_of_injOn (fun f => f u0) (fun _ _ => mem_coe.2 (mem_univ _))
          fun f hf g hg h => funext fun u => ?_
        rw [hC, mem_coe, mem_filter] at hf hg
        by_cases hu : u = u0
        · rw [hu]; exact h
        · rw [hf.2.1 u (by simpa using hu), hg.2.1 u (by simpa using hu)]
      simpa using hmap
    | succ k ih =>
      intro hk
      obtain ⟨A, E, hA, hE, hk', hcount⟩ := ih (by omega)
      have hex : ∃ i, ¬(s0 i ∈ A ↔ s1 i ∈ A) := by
        by_contra h
        push Not at h
        have hne : A.Nonempty := card_pos.1 (by omega)
        have := hc (· ∈ A) h hne
        have hAu : A = univ := eq_univ_of_forall this
        rw [hAu, card_univ] at hA
        omega
      obtain ⟨i, hi⟩ := hex
      have hiE : i ∉ E := fun h => hi (iff_of_true (hE i h).1 (hE i h).2)
      obtain ⟨w, u, hwA, huA, hw01⟩ : ∃ w u, w ∉ A ∧ u ∈ A
          ∧ ((s0 i = u ∧ s1 i = w) ∨ (s0 i = w ∧ s1 i = u)) := by
        by_cases h0 : s0 i ∈ A
        · exact ⟨s1 i, s0 i, fun h => hi (iff_of_true h0 h), h0, Or.inl ⟨rfl, rfl⟩⟩
        · have h1 : s1 i ∈ A := by
            by_contra h
            exact hi (iff_of_false h0 h)
          exact ⟨s0 i, s1 i, h0, h1, Or.inr ⟨rfl, rfl⟩⟩
      have hend : s0 i ∈ insert w A ∧ s1 i ∈ insert w A := by
        rcases hw01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1]; exact ⟨mem_insert_of_mem huA, mem_insert_self _ _⟩
        · rw [h0, h1]; exact ⟨mem_insert_self _ _, mem_insert_of_mem huA⟩
      set d : ℕ := if adj i then j else N with hd
      have hfib : (C (insert w A) (insert i E)).card ≤ d * (C A E).card := by
        refine card_le_mul_card_image_of_maps_to (f := fun f => Function.update f w 0)
          (fun f hf => ?_) d fun g hg => ?_
        · rw [hC, mem_filter] at hf ⊢
          refine ⟨mem_univ _, fun x hx => ?_, fun k hk ha => ?_⟩
          · rcases eq_or_ne x w with rfl | hxw
            · simp
            rw [Function.update_of_ne hxw]
            exact hf.2.1 x (by simp [hxw, hx])
          · have h0 : s0 k ≠ w := fun h => hwA (h ▸ (hE k hk).1)
            have h1 : s1 k ≠ w := fun h => hwA (h ▸ (hE k hk).2)
            rw [Function.update_of_ne h0, Function.update_of_ne h1]
            exact hf.2.2 k (mem_insert_of_mem hk) ha
        · set Nb : Finset (Fin N) := if adj i then univ.filter (fun y => G.Adj (g u) y) else univ with hNb
          have hNbc : Nb.card = d := by
            rw [hNb, hd]
            split_ifs
            · rw [← hG (g u), ← Set.ncard_coe_finset]
              congr 1
              ext y; simp
            · simp
          rw [← hNbc]
          refine card_le_card_of_injOn (fun f => f w) (fun f hf => ?_) fun f hf f' hf' h => ?_
          · rw [mem_coe, mem_filter] at hf
            obtain ⟨hf, hfg⟩ := hf
            rw [hC, mem_filter] at hf
            rw [mem_coe, hNb]
            split_ifs with ha
            · rw [mem_filter]
              refine ⟨mem_univ _, ?_⟩
              have huw : u ≠ w := fun h => hwA (h ▸ huA)
              have hgu : g u = f u := by rw [← hfg, Function.update_of_ne huw]
              have := hf.2.2 i (mem_insert_self _ _) ha
              rcases hw01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
              · rw [h0, h1] at this; rwa [hgu]
              · rw [h0, h1] at this; rw [hgu]; exact this.symm
            · exact mem_univ _
          · rw [mem_coe, mem_filter] at hf hf'
            funext x
            rcases eq_or_ne x w with rfl | hxw
            · exact h
            have e := congrFun (hf.2.trans hf'.2.symm) x
            simpa [Function.update_of_ne hxw] using e
      refine ⟨insert w A, insert i E, by rw [card_insert_of_notMem hwA, hA], fun k hk => ?_, ?_, ?_⟩
      · rcases mem_insert.1 hk with rfl | hk
        · exact hend
        · exact ⟨mem_insert_of_mem (hE k hk).1, mem_insert_of_mem (hE k hk).2⟩
      · rw [filter_insert, filter_insert]
        by_cases ha : adj i
        · rw [if_pos ha, if_neg (not_not_intro ha),
            card_insert_of_notMem fun h => hiE (mem_filter.1 h).1]
          omega
        · rw [if_neg ha, if_pos ha, card_insert_of_notMem fun h => hiE (mem_filter.1 h).1]
          omega
      · refine hfib.trans ?_
        refine (Nat.mul_le_mul_left d hcount).trans (le_of_eq ?_)
        rw [filter_insert, filter_insert, hd]
        by_cases ha : adj i
        · rw [if_pos ha, if_pos ha, if_neg (not_not_intro ha),
            card_insert_of_notMem fun h => hiE (mem_filter.1 h).1, pow_succ]
          ring
        · rw [if_neg ha, if_neg ha, if_pos ha,
            card_insert_of_notMem fun h => hiE (mem_filter.1 h).1, pow_succ]
          ring
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨u0⟩
  obtain ⟨A, E, hA, _, hk, hcount⟩ := grow (Fintype.card V - 1) (by omega)
  have hAu : A = univ := eq_univ_of_card A (by omega)
  refine ⟨(E.filter adj).card, (E.filter fun i => ¬adj i).card, by omega,
    card_le_card (filter_subset_filter _ (subset_univ _)),
    card_le_card (filter_subset_filter _ (subset_univ _)), le_trans (card_le_card fun f hf => ?_) hcount⟩
  rw [mem_filter] at hf
  rw [hC, mem_filter]
  exact ⟨mem_univ _, fun u hu => absurd (hAu ▸ mem_univ u) hu, fun i _ ha => hf.2 i ha⟩

/-- The number of placements, divided by the normalisation. -/
lemma placements_le (G : SimpleGraph (Fin N)) (hG : IsRegular G j) (hj : 0 < j) (hjN : j ≤ N)
    (adj : I → Prop) [DecidablePred adj] (s0 s1 : I → V) (hc : Conn s0 s1) [Nonempty V]
    (hn : Fintype.card V ≤ Fintype.card I + 1) :
    ((univ.filter fun f : V → Fin N => ∀ i, adj i → G.Adj (f (s0 i)) (f (s1 i))).card : ℝ)
        / ((j : ℝ) ^ (univ.filter adj).card * (N : ℝ) ^ (univ.filter fun i => ¬adj i).card)
      ≤ N / (j : ℝ) ^ (Fintype.card I + 1 - Fintype.card V) := by
  obtain ⟨ca, cc, h1, h2, h3, h4⟩ := count_le G hG adj s0 s1 hc
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hN' : (0 : ℝ) < N := lt_of_lt_of_le hj' (by exact_mod_cast hjN)
  set a := (univ.filter adj).card with ha
  set b := (univ.filter fun i => ¬adj i).card with hb
  have hab : a + b = Fintype.card I := card_filter_add_card_filter_not _
  have e : Fintype.card I + 1 - Fintype.card V = (a - ca) + (b - cc) := by omega
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : ((univ.filter fun f : V → Fin N => ∀ i, adj i → G.Adj (f (s0 i)) (f (s1 i))).card : ℝ)
      ≤ N * (j : ℝ) ^ ca * (N : ℝ) ^ cc := by exact_mod_cast h4
  have h6 : (j : ℝ) ^ (b - cc) ≤ (N : ℝ) ^ (b - cc) :=
    pow_le_pow_left₀ hj'.le (by exact_mod_cast hjN) _
  have ea : (j : ℝ) ^ a = (j : ℝ) ^ ca * (j : ℝ) ^ (a - ca) := by
    rw [← pow_add, Nat.add_sub_cancel' h2]
  have eb : (N : ℝ) ^ b = (N : ℝ) ^ cc * (N : ℝ) ^ (b - cc) := by
    rw [← pow_add, Nat.add_sub_cancel' h3]
  rw [ea, eb, pow_add]
  calc _ ≤ (N * (j : ℝ) ^ ca * (N : ℝ) ^ cc) * ((j : ℝ) ^ (a - ca) * (N : ℝ) ^ (b - cc)) :=
        mul_le_mul h5 (mul_le_mul_of_nonneg_left h6 (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

end Count

/-! ## (R3) -/

/-- A forest with an edge has a vertex of degree one. -/
lemma exists_degree_one {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (hK : K.IsAcyclic) (he : ∃ a b, K.Adj a b) : ∃ u, K.degree u = 1 := by
  by_contra h
  push Not at h
  obtain ⟨a, b, hab⟩ := he
  set S : Set V := {u | ∃ w, K.Adj u w} with hS
  have : Nonempty S := ⟨⟨a, b, hab⟩⟩
  have hac : (K.induce S).IsAcyclic := hK.induce S
  have hle := hac.ncard_edgeSet_add_one_le_card
  have hdeg : ∀ u : S, 2 ≤ (K.induce S).degree u := by
    rintro ⟨u, w, huw⟩
    have h1 : (K.induce S).degree ⟨u, w, huw⟩ = K.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h) fun y hy => ?_
      · rw [SimpleGraph.mem_neighborFinset] at hx ⊢
        exact hx
      · rw [SimpleGraph.mem_neighborFinset] at hy
        exact ⟨⟨y, u, hy.symm⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hy, rfl⟩
    have h2 : 0 < K.degree u := (K.degree_pos_iff_exists_adj u).2 ⟨w, huw⟩
    have := h u
    omega
  have hsum := (K.induce S).sum_degrees_eq_twice_card_edges
  have h3 : ∑ _u : S, 2 ≤ ∑ u : S, (K.induce S).degree u := sum_le_sum fun u _ => hdeg u
  rw [sum_const, card_univ, smul_eq_mul, hsum] at h3
  have h4 : (K.induce S).edgeSet.ncard = (K.induce S).edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [h4, Nat.card_eq_fintype_card] at hle
  omega

section R3

variable {n r v : ℕ}

/-- The pairs carried by the adjacency links. -/
def apairs (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : Finset (Sym2 (Fin v)) :=
  (univ.filter fun i => τ i = true).image fun i => s(s (i, 0), s (i, 1))

/-- The pairs carried by the constant links. -/
def cpairs (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) : Finset (Sym2 (Fin v)) :=
  (univ.filter fun i => τ i = false).image fun i => s(s (i, 0), s (i, 1))

lemma apair_items (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) (a : Fin r → Fin v) (i : Fin n)
    (e : Sym2 (Fin v)) :
    e ∈ apair (items τ s a (Sum.inl i)) ↔ τ i = true ∧ e = s(s (i, 0), s (i, 1)) := by
  change e ∈ apair (Sum.inl (τ i, s (i, 0), s (i, 1)) : Item (Fin v)) ↔ _
  cases τ i <;> simp [apair]

/-- **(R3)**: with at most one mark, a connected shape with `v ≤ n` has `v ≤ u + l`. -/
theorem r3 {m : ℕ → ℂ} (h0 : m 0 = 1) (h1 : m 1 = 0) {τ : Fin n → Bool} {s : Fin n × Fin 2 → Fin v}
    (hs : Function.Surjective s) {a : Fin r → Fin v} (hk : kap m (items τ s a) ≠ 0) (hr : r ≤ 1)
    (hv : v ≤ n) (hn : 0 < n) : v ≤ (apairs τ s).card + ncst τ := by
  by_contra hcon
  push Not at hcon
  set h := items τ s a with hh
  -- the simple graph of all links is a tree
  set H : SimpleGraph (Fin v) := SimpleGraph.fromEdgeSet ((apairs τ s ∪ cpairs τ s : Finset _) : Set _)
    with hH
  have hv0 : 0 < v := by
    obtain ⟨u, _⟩ : ∃ u : Fin v, True := ⟨s (⟨0, hn⟩, 0), trivial⟩
    exact u.pos
  have : Nonempty (Fin v) := ⟨⟨0, hv0⟩⟩
  have hHconn : H.Connected := by
    refine ⟨fun x y => ?_⟩
    have hP : ∀ i, H.Reachable x (s (i, 0)) ↔ H.Reachable x (s (i, 1)) := by
      intro i
      rcases eq_or_ne (s (i, 0)) (s (i, 1)) with he | hne
      · rw [he]
      have hadj : H.Adj (s (i, 0)) (s (i, 1)) := by
        rw [hH, SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, hne⟩
        rw [coe_union, Set.mem_union, mem_coe, mem_coe, apairs, cpairs, mem_image, mem_image]
        cases hτ : τ i
        · exact Or.inr ⟨i, mem_filter.2 ⟨mem_univ _, hτ⟩, rfl⟩
        · exact Or.inl ⟨i, mem_filter.2 ⟨mem_univ _, hτ⟩, rfl⟩
      exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    exact closed_eq_univ h0 hs hk (fun z => H.Reachable x z) hP ⟨x, .refl x⟩ y
  have hcl : (cpairs τ s).card ≤ ncst τ := card_image_le
  have hHe : H.edgeSet ⊆ ((apairs τ s ∪ cpairs τ s : Finset _) : Set _) := by
    rw [hH, SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  have hcard1 : v ≤ H.edgeSet.ncard + 1 := by
    have := hHconn.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at this
  have hcard2 : H.edgeSet.ncard ≤ (apairs τ s ∪ cpairs τ s).card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hHe (finite_toSet _)
  have hun := card_union_le (apairs τ s) (cpairs τ s)
  have hsum : (apairs τ s).card + ncst τ + 1 = v := by omega
  have hcpc : (cpairs τ s).card = ncst τ := by omega
  have hdisj : Disjoint (apairs τ s) (cpairs τ s) := by
    rw [← card_union_eq_card_add_card]
    omega
  have htree : H.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hHconn, ?_⟩
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Fin v), Fintype.card_fin]
    omega
  have hcinj : Set.InjOn (fun i => s(s (i, 0), s (i, 1)))
      ((univ.filter fun i => τ i = false) : Finset (Fin n)) := by
    rw [← card_image_iff]
    exact hcpc
  have hnl : ∀ i, τ i = true → s (i, 0) ≠ s (i, 1) := by
    intro i hi he
    exact kap_no_loop h hk (Sum.inl i) _ ((apair_items τ s a i _).2 ⟨hi, rfl⟩) (Sym2.mk_isDiag_iff.2 he)
  have hcnl : ∀ i, τ i = false → s (i, 0) ≠ s (i, 1) := by
    intro i hi he
    -- a constant loop would make the simple graph too small
    have hmem : s(s (i, 0), s (i, 1)) ∈ apairs τ s ∪ cpairs τ s :=
      mem_union_right _ (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩)
    have hnot : s(s (i, 0), s (i, 1)) ∉ H.edgeSet := by
      rw [SimpleGraph.mem_edgeSet]
      exact fun h => h.ne he
    have : H.edgeSet ⊆ (((apairs τ s ∪ cpairs τ s).erase s(s (i, 0), s (i, 1)) : Finset _) : Set _) := by
      intro e he'
      rw [coe_erase]
      exact ⟨hHe he', fun h => hnot (h ▸ he')⟩
    have h2 := Set.ncard_le_ncard this (finite_toSet _)
    rw [Set.ncard_coe_finset, card_erase_of_mem hmem] at h2
    have := card_pos.2 ⟨_, hmem⟩
    omega
  -- some adjacency pair is carried twice
  have hdup : ∃ i k, i ≠ k ∧ τ i = true ∧ τ k = true ∧ s(s (i, 0), s (i, 1)) = s(s (k, 0), s (k, 1)) := by
    have hlt : (apairs τ s).card < (univ.filter fun i => τ i = true).card := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => τ i = true)
      simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
      unfold ncst at hsum
      omega
    unfold apairs at hlt
    obtain ⟨i, hi, k, hk', hik, he⟩ := exists_ne_map_eq_of_card_image_lt hlt
    exact ⟨i, k, hik, (mem_filter.1 hi).2, (mem_filter.1 hk').2, he⟩
  -- every block with a link carries a mark
  set φ : Finset (Fin n ⊕ Fin r) → Prop := fun B =>
    (∀ i, Sum.inl i ∈ B → 1 ≤ nmk h B) ∧ (∀ e, Dup h B e → 2 ≤ nmk h B) with hφ
  have hmark : φ univ := by
    refine of_cum_ne_zero (Mf (momS m) h) φ (fun B hB => ?_) (fun B C hd hB hC => ?_) univ hk
    · have hV : Valid (B.val.map h) := by
        by_contra hV
        exact hB (by rw [Mf_momS, if_neg hV])
      have hdg : ∀ u, dg h B u ≠ 1 := fun u hu => hB (by
        rw [Mf_momS, if_pos hV]
        exact prod_eq_zero (mem_univ u) (by rw [hu, h1]))
      refine ⟨fun i0 hi0 => ?_, fun e ⟨i, hi, k, hk', hik, he, he'⟩ =>
        absurd ((valid_nodup hV).1 i hi k hk' e he he') hik⟩
      by_contra hm
      have hnom : ∀ x ∈ B, ∃ i, x = Sum.inl i := by
        rintro (i | q) hx
        · exact ⟨i, rfl⟩
        · have : 0 < nmk h B := card_pos.2 ⟨Sum.inr q, mem_filter.2 ⟨hx, rfl⟩⟩
          omega
      set J : Finset (Fin n) := univ.filter fun i => Sum.inl i ∈ B with hJ
      have hBJ : B = J.map Function.Embedding.inl := by
        ext x
        rw [mem_map]
        constructor
        · intro hx
          obtain ⟨i, rfl⟩ := hnom x hx
          exact ⟨i, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact (mem_filter.1 hi).2
      set pr : Fin n → Sym2 (Fin v) := fun i => s(s (i, 0), s (i, 1)) with hpr
      have hinj : Set.InjOn pr J := by
        intro i hi k hk' he
        have hiB := (mem_filter.1 hi).2
        have hkB := (mem_filter.1 hk').2
        have hmemA : ∀ i, τ i = true → pr i ∈ apairs τ s := fun i hi =>
          mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩
        have hmemC : ∀ i, τ i = false → pr i ∈ cpairs τ s := fun i hi =>
          mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩
        cases hi1 : τ i <;> cases hk1 : τ k
        · exact hcinj (mem_filter.2 ⟨mem_univ _, hi1⟩) (mem_filter.2 ⟨mem_univ _, hk1⟩) he
        · exact absurd (hmemC i hi1) (disjoint_left.1 hdisj (he ▸ hmemA k hk1))
        · exact absurd (hmemC k hk1) (disjoint_left.1 hdisj (he ▸ hmemA i hi1))
        · have := (valid_nodup hV).1 _ hiB _ hkB (pr i) ((apair_items τ s a i _).2 ⟨hi1, rfl⟩)
            ((apair_items τ s a k _).2 ⟨hk1, he⟩)
          exact Sum.inl_injective this
      have hne : ∀ i, s (i, 0) ≠ s (i, 1) := fun i => by
        cases hi : τ i
        exacts [hcnl i hi, hnl i hi]
      set K : SimpleGraph (Fin v) := SimpleGraph.fromEdgeSet ((J.image pr : Finset _) : Set _) with hK
      have hKH : K ≤ H := by
        refine SimpleGraph.fromEdgeSet_mono ?_
        intro e he
        obtain ⟨i, _, rfl⟩ := mem_image.1 he
        rw [coe_union, Set.mem_union]
        cases hτ : τ i
        · exact Or.inr (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hτ⟩, rfl⟩)
        · exact Or.inl (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hτ⟩, rfl⟩)
      have hKac : K.IsAcyclic := htree.isAcyclic.anti hKH
      have hKadj : ∀ x y, K.Adj x y ↔ s(x, y) ∈ J.image pr := by
        intro x y
        rw [hK, SimpleGraph.fromEdgeSet_adj, mem_coe]
        refine ⟨fun h => h.1, fun h => ⟨h, fun hxy => ?_⟩⟩
        obtain ⟨i, _, hi⟩ := mem_image.1 h
        subst hxy
        have : (pr i).IsDiag := by rw [hi]; exact Sym2.mk_isDiag_iff.2 rfl
        exact hne i (Sym2.mk_isDiag_iff.1 this)
      have hKe : ∃ x y, K.Adj x y :=
        ⟨s (i0, 0), s (i0, 1), (hKadj _ _).2 (mem_image.2 ⟨i0, mem_filter.2 ⟨mem_univ _, hi0⟩, rfl⟩)⟩
      obtain ⟨u, hu⟩ := exists_degree_one K hKac hKe
      apply hdg u
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hu
      have hcount : dg h B u = (J.filter fun i => u ∈ pr i).card := by
        unfold dg
        rw [hBJ, sum_map, card_filter]
        refine sum_congr rfl fun i _ => ?_
        have hv2 : vtx (h (Function.Embedding.inl i)) = {s (i, 0), s (i, 1)} := rfl
        rw [hv2]
        have := hne i
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, hpr,
          Sym2.mem_iff]
        by_cases e0 : u = s (i, 0)
        · subst e0
          simp [this]
        · by_cases e1 : u = s (i, 1)
          · subst e1
            simp [this.symm]
          · simp [e0, e1]
      rw [hcount]
      have hb : (K.neighborFinset u).card = (J.filter fun i => u ∈ pr i).card := by
        refine card_bij (fun w hw => Classical.choose (mem_image.1
          ((hKadj _ _).1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)))) (fun w hw => ?_)
          (fun w hw w' hw' he => ?_) fun i hi => ?_
        · have h := Classical.choose_spec (mem_image.1
            ((hKadj _ _).1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)))
          rw [mem_filter]
          exact ⟨h.1, by rw [h.2]; exact Sym2.mem_mk_left _ _⟩
        · have h := Classical.choose_spec (mem_image.1
            ((hKadj _ _).1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)))
          have h' := Classical.choose_spec (mem_image.1
            ((hKadj _ _).1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hw')))
          have h2 := h.2
          have h2' := h'.2
          rw [he] at h2
          exact Sym2.congr_right.1 (h2.symm.trans h2')
        · rw [mem_filter] at hi
          obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hi.2
          have hadj : w ∈ K.neighborFinset u := by
            rw [SimpleGraph.mem_neighborFinset, hKadj, ← hw]
            exact mem_image_of_mem _ hi.1
          refine ⟨w, hadj, ?_⟩
          have h := Classical.choose_spec (mem_image.1
            ((hKadj _ _).1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hadj)))
          exact hinj h.1 hi.1 (h.2.trans hw.symm)
      rw [← hb]
      exact hu
    · have e : nmk h (B ∪ C) = nmk h B + nmk h C := by
        unfold nmk
        rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
      refine ⟨fun i hi => ?_, fun e' he => ?_⟩
      · rw [e]
        rcases mem_union.1 hi with hi | hi
        · exact le_add_right (hB.1 i hi)
        · exact le_add_left (hC.1 i hi)
      · obtain ⟨x, hx, y, hy, hxy, hex, hey⟩ := he
        have links : ∀ z, e' ∈ apair (h z) → ∃ i, z = Sum.inl i := by
          rintro (i | q) hz
          · exact ⟨i, rfl⟩
          · simp [hh, items, apair] at hz
        obtain ⟨i, rfl⟩ := links x hex
        obtain ⟨k, rfl⟩ := links y hey
        rw [e]
        rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
        · exact le_add_right (hB.2 e' ⟨_, hx, _, hy, hxy, hex, hey⟩)
        · exact add_le_add (hB.1 i hx) (hC.1 k hy)
        · exact add_le_add (hB.1 k hy) (hC.1 i hx)
        · exact le_add_left (hC.2 e' ⟨_, hx, _, hy, hxy, hex, hey⟩)
  obtain ⟨i, k, hik, hi, hk1, he⟩ := hdup
  have h2 := hmark.2 _ ⟨Sum.inl i, mem_univ _, Sum.inl k, mem_univ _, fun h => hik (Sum.inl_injective h),
    (apair_items τ s a i _).2 ⟨hi, rfl⟩, (apair_items τ s a k _).2 ⟨hk1, he⟩⟩
  have h3 : nmk h univ ≤ r := by
    have : (univ.filter fun x => (h x).isRight) ⊆ (univ : Finset (Fin r)).map Function.Embedding.inr := by
      rintro (i | q) hx
      · exact absurd (mem_filter.1 hx).2 (by simp [hh, items])
      · exact mem_map.2 ⟨q, mem_univ _, rfl⟩
    have := card_le_card this
    rwa [card_map, card_univ, Fintype.card_fin] at this
  omega

end R3

end

end BoundedDegree.Local
