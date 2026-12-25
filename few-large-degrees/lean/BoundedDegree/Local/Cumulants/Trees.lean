module

public import BoundedDegree.Local.Cumulants.Merged

@[expose] public section

/-!
# Trees: the counts are `N (1 + O(1/j))`; the alternating sum of the typical values
-/

namespace BoundedDegree.Local

open Finset Complex BoundedDegree.Cum BoundedDegree
open scoped Classical

noncomputable section

/-- A connected multigraph with `|V| = |I| + 1` has at least `N ∏ (j or N)` placements. -/
theorem tree_count {N j : ℕ} (G : SimpleGraph (Fin N)) (hG : IsRegular G j) :
    ∀ (k : ℕ) (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
      (adj : I → Prop) [DecidablePred adj] (s0 s1 : I → V), Conn s0 s1 → Fintype.card I = k →
      Fintype.card V = k + 1 →
      N * ∏ i, (if adj i then j else N)
        ≤ (univ.filter fun f : V → Fin N => ∀ i, adj i → G.Adj (f (s0 i)) (f (s1 i))).card := by
  intro k
  induction k with
  | zero =>
    intro I V _ _ _ _ adj _ s0 s1 _ hI hV
    have : IsEmpty I := Fintype.card_eq_zero_iff.1 hI
    rw [filter_true_of_mem fun f _ i => isEmptyElim i, card_univ, Fintype.card_fun, hV,
      Fintype.card_fin]
    simp
  | succ k ih =>
    intro I V _ _ _ _ adj _ s0 s1 hc hI hV
    set K : SimpleGraph V := SimpleGraph.fromEdgeSet
      ((univ.image fun i => s(s0 i, s1 i) : Finset (Sym2 V)) : Set (Sym2 V)) with hK
    have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have hKc : K.Connected := by
      refine ⟨fun x y => ?_⟩
      refine hc (fun z => K.Reachable x z) (fun i => ?_) ⟨x, .refl x⟩ y
      rcases eq_or_ne (s0 i) (s1 i) with he | hn'
      · rw [he]
      have hadj : K.Adj (s0 i) (s1 i) := by
        rw [hK, SimpleGraph.fromEdgeSet_adj, mem_coe, mem_image]
        exact ⟨⟨i, mem_univ _, rfl⟩, hn'⟩
      exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    have hsub : K.edgeSet ⊆ ((univ.image fun i => s(s0 i, s1 i) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rw [hK, SimpleGraph.edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have hcard : (univ.image fun i => s(s0 i, s1 i)).card ≤ k + 1 :=
      card_image_le.trans (by rw [card_univ, hI])
    have hle := hKc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, hV, Nat.card_coe_set_eq] at hle
    have h1 : K.edgeSet.ncard ≤ (univ.image fun i => s(s0 i, s1 i)).card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (finite_toSet _)
    have himg : (univ.image fun i => s(s0 i, s1 i)).card = k + 1 := by omega
    have hinj : Function.Injective fun i => s(s0 i, s1 i) := by
      have h2 : Set.InjOn (fun i => s(s0 i, s1 i)) (univ : Finset I) :=
        card_image_iff.1 (by rw [himg, card_univ, hI])
      exact fun a b h => h2 (mem_univ a) (mem_univ b) h
    have heq : K.edgeSet = ((univ.image fun i => s(s0 i, s1 i) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      refine Set.eq_of_subset_of_ncard_le hsub ?_ (finite_toSet _)
      rw [Set.ncard_coe_finset]; omega
    have hnoloop : ∀ i, s0 i ≠ s1 i := by
      intro i he
      have : s(s0 i, s1 i) ∈ K.edgeSet := by
        rw [heq, mem_coe, mem_image]; exact ⟨i, mem_univ _, rfl⟩
      exact K.not_isDiag_of_mem_edgeSet this (Sym2.mk_isDiag_iff.2 he)
    have hKt : K.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hKc, ?_⟩
      rw [Nat.card_coe_set_eq, heq, Set.ncard_coe_finset, himg, Nat.card_eq_fintype_card, hV]
    have hedge : ∃ a b, K.Adj a b := by
      have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨i⟩ := this
      refine ⟨s0 i, s1 i, ?_⟩
      rw [hK, SimpleGraph.fromEdgeSet_adj, mem_coe, mem_image]
      exact ⟨⟨i, mem_univ _, rfl⟩, hnoloop i⟩
    obtain ⟨u, hu⟩ := exists_degree_one K hKt.isAcyclic hedge
    obtain ⟨w, hw, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hu
    have huw : w ≠ u := fun h => K.irrefl (h ▸ hw)
    obtain ⟨i0, hi0⟩ : ∃ i0, s(s0 i0, s1 i0) = s(u, w) := by
      rw [← SimpleGraph.mem_edgeSet, heq, mem_coe, mem_image] at hw
      obtain ⟨i, _, hi⟩ := hw
      exact ⟨i, hi⟩
    have hother : ∀ i, i ≠ i0 → s0 i ≠ u ∧ s1 i ≠ u := by
      intro i hi
      have key : ∀ z, s(s0 i, s1 i) = s(u, z) → False := by
        intro z hz
        have : K.Adj u z := by
          rw [← SimpleGraph.mem_edgeSet, heq, mem_coe, mem_image]; exact ⟨i, mem_univ _, hz⟩
        have := huniq z this
        exact hi (hinj (by change s(s0 i, s1 i) = s(s0 i0, s1 i0); rw [hz, hi0, this]))
      exact ⟨fun h => key (s1 i) (by rw [h]), fun h => key (s0 i) (by rw [h, Sym2.eq_swap])⟩
    set I' := {i : I // i ≠ i0}
    set V' := {z : V // z ≠ u}
    set t0 : I' → V' := fun i => ⟨s0 i.1, (hother i.1 i.2).1⟩
    set t1 : I' → V' := fun i => ⟨s1 i.1, (hother i.1 i.2).2⟩
    have hcI' : Fintype.card I' = k := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hI]; omega
    have hcV' : Fintype.card V' = k + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hV]; omega
    have hc' : Conn t0 t1 := by
      intro P hP hne' z
      set Q : V → Prop := fun x => if h : x ≠ u then P ⟨x, h⟩ else P ⟨w, huw⟩ with hQ
      have hQv : ∀ x : V', Q x.1 = P x := fun x => dif_pos x.2
      have hQu : Q u = P ⟨w, huw⟩ := by simp [hQ]
      have hQw : Q w = P ⟨w, huw⟩ := hQv ⟨w, huw⟩
      have := hc Q (fun i => ?_) (by
        obtain ⟨x, hx⟩ := hne'
        exact ⟨x.1, by rwa [hQv]⟩) z.1
      · rwa [hQv] at this
      by_cases hi : i = i0
      · subst hi
        rcases Sym2.eq_iff.1 hi0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, hQu, hQw]
      · have e0 : Q (s0 i) = P (t0 ⟨i, hi⟩) := hQv (t0 ⟨i, hi⟩)
        have e1 : Q (s1 i) = P (t1 ⟨i, hi⟩) := hQv (t1 ⟨i, hi⟩)
        rw [e0, e1]
        exact hP ⟨i, hi⟩
    have hih := ih I' V' (fun i => adj i.1) t0 t1 hc' hcI' hcV'
    set A' := univ.filter fun g : V' → Fin N => ∀ i : I', adj i.1 → G.Adj (g (t0 i)) (g (t1 i)) with hA'
    set ch : (V' → Fin N) → Finset (Fin N) := fun g =>
      if adj i0 then G.neighborFinset (g ⟨w, huw⟩) else univ with hch
    have hchc : ∀ g, (ch g).card = if adj i0 then j else N := by
      intro g
      simp only [hch]
      split_ifs
      · exact (Set.ncard_eq_toFinset_card' _).symm.trans (hG _)
      · rw [card_univ, Fintype.card_fin]
    set ext : (Σ _ : V' → Fin N, Fin N) → (V → Fin N) := fun p x =>
      if h : x ≠ u then p.1 ⟨x, h⟩ else p.2 with hext
    have hle2 : (A'.sigma ch).card
        ≤ (univ.filter fun f : V → Fin N => ∀ i, adj i → G.Adj (f (s0 i)) (f (s1 i))).card := by
      refine card_le_card_of_injOn ext (fun p hp => ?_) (fun p _ q _ h => ?_)
      · rw [mem_coe, mem_sigma, hA', mem_filter] at hp
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, fun i hi => ?_⟩
        have ev : ∀ x : V', ext p x.1 = p.1 x := fun x => dif_pos x.2
        have eu : ext p u = p.2 := by simp [hext]
        by_cases hii : i = i0
        · subst hii
          have h2 := hp.2
          simp only [hch, if_pos hi, SimpleGraph.mem_neighborFinset] at h2
          have ew : ext p w = p.1 ⟨w, huw⟩ := ev ⟨w, huw⟩
          rcases Sym2.eq_iff.1 hi0 with ⟨a, b⟩ | ⟨a, b⟩
          · rw [a, b, eu, ew]; exact h2.symm
          · rw [a, b, eu, ew]; exact h2
        · have e0 : ext p (s0 i) = p.1 (t0 ⟨i, hii⟩) := ev (t0 ⟨i, hii⟩)
          have e1 : ext p (s1 i) = p.1 (t1 ⟨i, hii⟩) := ev (t1 ⟨i, hii⟩)
          rw [e0, e1]
          exact hp.1.2 ⟨i, hii⟩ hi
      · obtain ⟨g, a⟩ := p
        obtain ⟨g', a'⟩ := q
        have e1 : g = g' := by
          funext x
          have := congrFun h x.1
          simpa only [hext, dif_pos x.2] using this
        have e2 : a = a' := by
          have := congrFun h u
          simpa [hext] using this
        rw [e1, e2]
    rw [card_sigma, sum_congr rfl fun g _ => hchc g, sum_const, smul_eq_mul] at hle2
    refine le_trans ?_ hle2
    have hprod : (∏ i, if adj i then j else N)
        = (if adj i0 then j else N) * ∏ i : I', if adj i.1 then j else N := by
      rw [← mul_prod_erase univ _ (mem_univ i0)]
      congr 1
      exact prod_subtype _ (fun x => by simp) (fun i => if adj i then j else N)
    rw [hprod, show N * ((if adj i0 then j else N) * ∏ i : I', if adj i.1 then j else N)
      = (N * ∏ i : I', if adj i.1 then j else N) * (if adj i0 then j else N) by ring]
    exact Nat.mul_le_mul_right _ hih

attribute [-instance] Nat.decidableForallFin in
/-- **Trees:** `N^z T = N (1 + O(1/j))`. -/
lemma tree_NT {N j n v : ℕ} (G : SimpleGraph (Fin N)) (hG : IsRegular G j) (hj : 0 < j) (hjN : j ≤ N)
    (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v) (hc : Conn (fun i => s (i, 0)) (fun i => s (i, 1)))
    (hv : v = n + 1) : |NT G j n v τ s - N| ≤ (v : ℝ) ^ 2 * N / j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hN' : (0 : ℝ) < N := lt_of_lt_of_le hj' (by exact_mod_cast hjN)
  have hv0 : 0 < v := by omega
  have hup : NT G j n v τ s ≤ N := by
    have := NT_le G hG hj hjN τ s hc hv0 hv.le
    rwa [show n + 1 - v = 0 by omega, pow_zero, div_one] at this
  set I : Fin n → Prop := fun i => τ i = true with hI
  set B : ℝ := (j : ℝ) ^ (univ.filter I).card * (N : ℝ) ^ (univ.filter fun i => ¬I i).card with hB
  have hB0 : 0 < B := by positivity
  set All := univ.filter fun f : Fin v → Fin N => ∀ i, I i → G.Adj (f (s (i, 0))) (f (s (i, 1)))
    with hAll
  set Inj := All.filter fun f => Function.Injective f with hInj
  have hlow : (N : ℝ) * B ≤ (All.card : ℝ) := by
    have := tree_count G hG n (Fin n) (Fin v) I (fun i => s (i, 0)) (fun i => s (i, 1)) hc
      (Fintype.card_fin n) (by rw [Fintype.card_fin, hv])
    rw [prod_ite, prod_const, prod_const] at this
    rw [hB, hAll]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 (this.trans (le_of_eq ?_)))
    · push_cast; rfl
    · congr!
  -- non-injective placements
  have hcoll : ∀ x y : Fin v, x ≠ y →
      ((All.filter fun f => f x = f y).card : ℝ) ≤ N * B / j := by
    intro x y hxy
    set V' := {z : Fin v // z ≠ y}
    set r : Fin v → V' := fun z => if h : z ≠ y then ⟨z, h⟩ else ⟨x, hxy⟩ with hr
    set t0 : Fin n → V' := fun i => r (s (i, 0))
    set t1 : Fin n → V' := fun i => r (s (i, 1))
    have hrv : ∀ z : V', r z.1 = z := fun z => dif_pos z.2
    have hc' : Conn t0 t1 := by
      intro P hP hne z
      obtain ⟨z0, hz0⟩ := hne
      have := hc (fun u => P (r u)) hP ⟨z0.1, by rwa [hrv]⟩ z.1
      rwa [hrv] at this
    have : Nonempty V' := ⟨⟨x, hxy⟩⟩
    have hcV : Fintype.card V' = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega
    have h := placements_le G hG hj hjN I t0 t1 hc' (by rw [hcV, Fintype.card_fin]; omega)
    rw [Fintype.card_fin, hcV, show n + 1 - n = 1 by omega, pow_one, ← hB, div_le_iff₀ hB0] at h
    refine le_trans (Nat.cast_le.2 ?_) (h.trans_eq (by ring))
    refine card_le_card_of_injOn (fun f (z : V') => f z.1) (fun f hf => ?_) (fun f hf g hg he => ?_)
    · rw [mem_coe, mem_filter, hAll, mem_filter] at hf
      rw [mem_coe, mem_filter]
      have hfr : ∀ z, f (r z).1 = f z := by
        intro z
        by_cases h : z ≠ y
        · simp only [hr, dif_pos h]
        · rw [show r z = ⟨x, hxy⟩ from dif_neg h, not_not.1 h]
          exact hf.2
      refine ⟨mem_univ _, fun i hi => ?_⟩
      change G.Adj (f (r (s (i, 0))).1) (f (r (s (i, 1))).1)
      rw [hfr, hfr]
      exact hf.1.2 i hi
    · rw [mem_coe, mem_filter] at hf hg
      funext z
      by_cases h : z ≠ y
      · exact congrFun he ⟨z, h⟩
      · have hz : z = y := not_not.1 h
        rw [hz, ← hf.2, ← hg.2]
        exact congrFun he ⟨x, hxy⟩
  have hnon : ((All.filter fun f => ¬Function.Injective f).card : ℝ) ≤ (v : ℝ) ^ 2 * (N * B / j) := by
    have hsub : (All.filter fun f => ¬Function.Injective f)
        ⊆ (univ.filter fun p : Fin v × Fin v => p.1 ≠ p.2).biUnion fun p =>
          All.filter fun f => f p.1 = f p.2 := by
      intro f hf
      rw [mem_filter] at hf
      obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.1 hf.2
      exact mem_biUnion.2 ⟨(x, y), mem_filter.2 ⟨mem_univ _, hne⟩, mem_filter.2 ⟨hf.1, hxy⟩⟩
    refine (Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum fun p hp => hcoll p.1 p.2 (mem_filter.1 hp).2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (univ.filter fun p : Fin v × Fin v => p.1 ≠ p.2).card ≤ v ^ 2 :=
      (card_filter_le _ _).trans (by simp [sq])
    exact_mod_cast this
  have hsplit : (Inj.card : ℝ) + ((All.filter fun f => ¬Function.Injective f).card : ℝ) = All.card := by
    rw [hInj]
    exact_mod_cast card_filter_add_card_filter_not (s := All) Function.Injective
  -- the pattern count is the number of injective placements
  have hNT : NT G j n v τ s = (Inj.card : ℝ) / B := by
    have hz : (pat τ s).z = 1 := by rw [pat_z, if_pos (by omega)]
    have hnl : NoLoop τ s := by
      intro i _ he
      -- a tree shape has no loop
      have h2 := tree_count G hG n (Fin n) (Fin v) (fun k => k = i) (fun i => s (i, 0))
        (fun i => s (i, 1)) hc (Fintype.card_fin n) (by rw [Fintype.card_fin, hv])
      rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun f _ h => G.irrefl (by
        have := h i rfl
        rwa [he] at this))] at h2
      have : 0 < N * ∏ k : Fin n, (if k = i then j else N) := by
        refine Nat.mul_pos (by omega) (prod_pos fun _ _ => ?_)
        split_ifs <;> omega
      omega
    have hm : (univ.filter I).card = (pat τ s).m := by
      have h' := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => τ i = true)
      simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h'
      rw [pat_m]
      unfold ncst
      simp only [hI]
      omega
    have hlc : (univ.filter fun i => ¬I i).card = (pat τ s).l := by
      rw [pat_l]
      unfold ncst
      simp only [hI, Bool.not_eq_true]
    have hsum : ∑ f : Fin v ↪ Fin N,
        ((pat τ s).adjL.map fun p => if G.Adj (f p.1) (f p.2) then (1 : ℝ) else 0).prod
          = (Inj.card : ℝ) := by
      rw [sum_congr rfl fun (f : Fin v ↪ Fin N) _ => prod_adjL G τ s f]
      refine Eq.trans (b := (((univ : Finset (Fin v ↪ Fin N)).filter fun f =>
        ∀ i, τ i = true → G.Adj (f (s (i, 0))) (f (s (i, 1)))).card : ℝ)) ?_ ?_
      · rw [card_filter, Nat.cast_sum]
        exact sum_congr rfl fun f _ => by split_ifs <;> simp
      refine congrArg (fun k : ℕ => (k : ℝ)) ?_
      refine card_bij (fun f _ => ⇑f) (fun f hf => ?_) (fun f _ g _ h => DFunLike.coe_injective h)
        (fun g hg => ?_)
      · rw [mem_filter] at hf
        rw [hInj, mem_filter, hAll, mem_filter]
        exact ⟨⟨mem_univ _, hf.2⟩, f.injective⟩
      · rw [hInj, mem_filter, hAll, mem_filter] at hg
        exact ⟨⟨g, hg.2⟩, mem_filter.2 ⟨mem_univ _, hg.1.2⟩, rfl⟩
    unfold NT Pattern.T
    rw [if_neg (pat_hasLoop hnl)]
    change (N : ℝ) ^ (pat τ s).z * ((∑ f : Fin v ↪ Fin N,
      ((pat τ s).adjL.map fun p => if G.Adj (f p.1) (f p.2) then (1 : ℝ) else 0).prod)
        / ((j : ℝ) ^ (pat τ s).m * (N : ℝ) ^ ((pat τ s).l + (pat τ s).z))) = _
    rw [hsum, hz, hB, hm, hlc, pow_add]
    field_simp
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have h5 : (N : ℝ) * B - (v : ℝ) ^ 2 * (N * B / j) ≤ Inj.card := by linarith
  rw [hNT, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hB0]
  refine le_trans (le_of_eq ?_) h5
  field_simp

/-! ## The alternating sum of the typical values -/

/-- The pairs of links sharing a vertex. -/
def meet {n v : ℕ} (s : Fin n × Fin 2 → Fin v) : Finset (Finset (Fin n)) :=
  (univ.powersetCard 2).filter fun P => ∃ x, ∀ i ∈ P, x ∈ qof s i

lemma iota_map {n : ℕ} (F : Pattern) (T : Finset (Fin n)) (f : Fin n ↪ Sym2 (Fin F.v))
    (hH : F.H = T.map f) :
    F.iota = (((univ.powersetCard 2).filter fun P : Finset (Fin n) =>
      ∃ x, ∀ i ∈ P, x ∈ f i).filter fun P => P ⊆ T).card := by
  have h : (((univ.powersetCard 2).filter fun P : Finset (Fin n) => ∃ x, ∀ i ∈ P, x ∈ f i).filter
        fun P => P ⊆ T) = (T.powersetCard 2).filter fun P => ∃ x, ∀ i ∈ P, x ∈ f i := by
    ext P
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  unfold Pattern.iota
  rw [h, hH, powersetCard_map, filter_map, card_map]
  congr 1
  refine filter_congr fun P _ => ?_
  simp [Function.comp, mapEmbedding]

lemma iota_eq {n v : ℕ} (τ : Fin n → Bool) (s : Fin n × Fin 2 → Fin v)
    (hinj : Function.Injective (qof s)) :
    (pat τ s).iota = ((meet s).filter fun P => P ⊆ univ.filter fun i => τ i = true).card := by
  refine (iota_map (pat τ s) (univ.filter fun i => τ i = true) ⟨qof s, hinj⟩ ?_).trans ?_
  · rw [pat_H, map_eq_image]
    rfl
  · unfold meet
    congr!

lemma sum_tau_sup {n : ℕ} (x : ℝ) (P : Finset (Fin n)) :
    ∑ τ : Fin n → Bool, (if P ⊆ univ.filter (fun i => τ i = true) then
        (-1 : ℝ) ^ ncst τ * x ^ (univ.filter fun i => τ i = true).card else 0)
      = x ^ P.card * (x - 1) ^ (n - P.card) := by
  have h1 : ∑ τ : Fin n → Bool, (if P ⊆ univ.filter (fun i => τ i = true) then
        (-1 : ℝ) ^ ncst τ * x ^ (univ.filter fun i => τ i = true).card else 0)
      = ∑ T : Finset (Fin n), if P ⊆ T then (-1 : ℝ) ^ (univ \ T).card * x ^ T.card else 0 := by
    refine sum_bij' (fun τ _ => univ.filter fun i => τ i = true) (fun T _ => fun i => decide (i ∈ T))
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun τ _ => by funext i; simp)
      (fun T _ => by ext i; simp) fun τ _ => ?_
    rw [sign_ncst]
  rw [h1, ← sum_filter]
  have h2 : ∑ T ∈ univ.filter (fun T => P ⊆ T), (-1 : ℝ) ^ (univ \ T).card * x ^ T.card
      = ∑ U ∈ (univ \ P).powerset, x ^ P.card * (x ^ U.card * (-1) ^ ((univ \ P).card - U.card)) := by
    refine sum_bij' (fun T _ => T \ P) (fun U _ => P ∪ U) (fun T _ => ?_) (fun U _ => ?_)
      (fun T hT => ?_) (fun U hU => ?_) (fun T hT => ?_)
    · exact mem_powerset.2 (sdiff_subset_sdiff (subset_univ _) subset_rfl)
    · exact mem_filter.2 ⟨mem_univ _, subset_union_left⟩
    · exact union_sdiff_of_subset (mem_filter.1 hT).2
    · rw [mem_powerset] at hU
      exact union_sdiff_cancel_left (disjoint_of_subset_right hU disjoint_sdiff)
    · have hP := (mem_filter.1 hT).2
      have e1 : T.card = P.card + (T \ P).card := by
        rw [card_sdiff_of_subset hP]
        have := card_le_card hP
        omega
      have e2 : (univ \ T).card = (univ \ P).card - (T \ P).card := by
        have a := card_le_univ T
        have b := card_le_card hP
        rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
          card_sdiff_of_subset hP, card_univ]
        omega
      rw [e2, show x ^ T.card = x ^ P.card * x ^ (T \ P).card by rw [← pow_add, ← e1]]
      ring
  rw [h2, ← mul_sum, sum_pow_mul_eq_add_pow, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_fin, ← sub_eq_add_neg]

/-- **The alternating sum of `N^z t`** for distinct non-loop links. -/
theorem alt_t {N j n v : ℕ} (hN : 2 ≤ N) (hj : 0 < j) (s : Fin n × Fin 2 → Fin v)
    (hinj : Function.Injective (qof s)) (hd : ∀ i, ¬(qof s i).IsDiag) :
    ∑ τ : Fin n → Bool, (-1 : ℝ) ^ ncst τ * Nt N j τ s
      = (N.descFactorial v : ℝ) / (N : ℝ) ^ n
        * ((1 / ((N - 1 : ℕ) : ℝ)) ^ n - (1 / (j : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)) * (meet s).card
            * (((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 2 * (1 / ((N - 1 : ℕ) : ℝ)) ^ (n - 2))) := by
  set D : ℝ := ((N - 1 : ℕ) : ℝ) with hD
  have hD0 : 0 < D := by rw [hD]; exact_mod_cast (show 0 < N - 1 by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hxm : (N : ℝ) / D - 1 = 1 / D := by
    have : D = (N : ℝ) - 1 := by rw [hD, Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : (N : ℝ) - 1 ≠ 0 := by rw [← this]; exact hD0.ne'
    rw [this]; field_simp; ring
  set x : ℝ := (N : ℝ) / D with hx
  set δ : ℝ := 1 / (j : ℝ) - 1 / D with hδ
  set c : ℝ := (N.descFactorial v : ℝ) / (N : ℝ) ^ n with hc
  have hterm : ∀ τ : Fin n → Bool, (-1 : ℝ) ^ ncst τ * Nt N j τ s
      = c * ((if (∅ : Finset (Fin n)) ⊆ univ.filter (fun i => τ i = true) then
              (-1 : ℝ) ^ ncst τ * x ^ (univ.filter fun i => τ i = true).card else 0)
          - δ * ∑ P ∈ meet s, (if P ⊆ univ.filter (fun i => τ i = true) then
              (-1 : ℝ) ^ ncst τ * x ^ (univ.filter fun i => τ i = true).card else 0)) := by
    intro τ
    have hnl : NoLoop τ s := fun i _ he => hd i (Sym2.mk_isDiag_iff.2 he)
    have hAI : AdjInj τ s := fun a _ b _ h => hinj h
    have hm : (univ.filter fun i => τ i = true).card = n - ncst τ := by
      rw [← apairs_card hAI, apairs, card_image_of_injOn hAI]
    rw [if_pos (empty_subset _), Nt_eq (by omega) hnl, apairs_card hAI, iota_eq τ s hinj, hm,
      ← sum_filter, sum_const, nsmul_eq_mul]
    have hk := ncst_le τ
    have e : ((j : ℝ) / D) ^ (n - ncst τ) / ((j : ℝ) ^ (n - ncst τ) * (N : ℝ) ^ ncst τ)
        = x ^ (n - ncst τ) / (N : ℝ) ^ n := by
      have hn : (N : ℝ) ^ n = (N : ℝ) ^ (n - ncst τ) * (N : ℝ) ^ ncst τ := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hx, hn, div_pow, div_pow]
      field_simp
    have e' : (N.descFactorial v : ℝ) * ((j : ℝ) / D) ^ (n - ncst τ)
        / ((j : ℝ) ^ (n - ncst τ) * (N : ℝ) ^ ncst τ) = c * x ^ (n - ncst τ) := by
      rw [mul_div_assoc, e, hc]; ring
    rw [← hD, e', ← hδ]
    ring
  rw [sum_congr rfl fun τ _ => hterm τ, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_comm,
    sum_tau_sup x ∅]
  congr 1
  rw [card_empty, pow_zero, one_mul, Nat.sub_zero, hxm]
  congr 1
  rw [sum_congr rfl (g := fun _ => x ^ 2 * (x - 1) ^ (n - 2)) fun P hP => by
    rw [sum_tau_sup x P, (mem_powersetCard.1 (mem_filter.1 hP).1).2], sum_const, nsmul_eq_mul, hxm]
  ring

end

end BoundedDegree.Local
