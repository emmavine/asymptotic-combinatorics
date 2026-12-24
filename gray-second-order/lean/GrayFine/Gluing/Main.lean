module

public import GrayFine.Gluing.Pairs

/-!
# Section 10.2: the number of Hamilton cycles obtained

The choices in the ordinary layers are made one after the other. Then the Hamilton cycle and the matchings `ρ` determine all the choices.
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V)
open Splicing (hamCycleSet)
open scoped Classical

noncomputable section

namespace GrayFine.Glue

variable {d : ℕ}

/-- The choices: the horizontal edges and the matchings. -/
abbrev St (d : ℕ) := (ℕ → SimpleGraph (V d)) × (ℕ → SimpleGraph (V d))

/-- The conditions on the choices in the first `i` layers. -/
structure Ok {n : ℕ} (K : Cont d n) (Adm : SimpleGraph (V d) → Prop) (i : ℕ) (s : St d) : Prop where
  loc : K.Loc s.1 s.2 i
  inv : K.Inv s.1 s.2 i
  adm : ∀ a ≤ i, Adm (s.2 a)
  x_bot : ∀ a, i ≤ a → s.1 a = ⊥
  r_bot : ∀ a, i < a → s.2 a = ⊥

/-- The number of the sequences of choices. -/
theorem exists_states {n : ℕ} (K : Cont d n) (Adm : SimpleGraph (V d) → Prop) (h0 : Adm ⊥)
    (hAdm : ∀ R, Adm R → (∀ v, deg R v ≤ 1) ∧ Disjoint (ends R) K.all) (N : ℕ → ℕ)
    (hN : ∀ a : Fin n, LayerChoices Adm K.all (K.holes a) (N a.val)) :
    ∀ i ≤ n, ∃ 𝒮 : Finset (St d), ∏ a ∈ range i, N a ≤ 𝒮.card ∧ ∀ s ∈ 𝒮, Ok K Adm i s := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨{(fun _ => ⊥, fun _ => ⊥)}, by simp, fun s hs => ?_⟩
    rw [mem_singleton] at hs
    subst hs
    refine ⟨⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => ?_⟩, Cont.inv_zero, fun _ _ => h0, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [Cont.ends_bot]
    exact Finset.disjoint_empty_left _
  | succ i ih =>
    intro hin
    have hi : i < n := hin
    obtain ⟨𝒮, hS1, hS2⟩ := ih hi.le
    -- the choices in layer `i`
    have hex : ∀ s : St d, ∃ 𝒳 : Finset (SimpleGraph (V d)), ∃ f : SimpleGraph (V d) → SimpleGraph (V d), s ∈ 𝒮 →
        N i ≤ 𝒳.card ∧ ∀ X' ∈ 𝒳, LayerGraph K.all (K.holes ⟨i, hi⟩) (s.2 i) X' ∧ Adm (f X') ∧
          Opens (X' ⊔ s.2 i ⊔ K.pairs s.1 s.2 i hi) X' (f X') := by
      intro s
      by_cases hs : s ∈ 𝒮
      · have ok := hS2 s hs
        obtain ⟨𝒳, h1, h2⟩ := hN ⟨i, hi⟩ (s.2 i) (ok.adm i le_rfl) (K.pairs s.1 s.2 i hi) (Cont.pairs_pairing hi ok.loc)
        have h3 : ∀ X', ∃ R', X' ∈ 𝒳 → Adm R' ∧ Opens (X' ⊔ s.2 i ⊔ K.pairs s.1 s.2 i hi) X' R' := by
          intro X'
          by_cases hX' : X' ∈ 𝒳
          · obtain ⟨_, R', h4, h5⟩ := h2 X' hX'
            exact ⟨R', fun _ => ⟨h4, h5⟩⟩
          · exact ⟨⊥, fun h => absurd h hX'⟩
        choose f hf using h3
        exact ⟨𝒳, f, fun _ => ⟨h1, fun X' hX' => ⟨(h2 X' hX').1, hf X' hX'⟩⟩⟩
      · exact ⟨∅, id, fun h => absurd h hs⟩
    choose 𝒳 f hf using hex
    let nxt (q : Σ _ : St d, SimpleGraph (V d)) : St d :=
      (Function.update q.1.1 i q.2, Function.update q.1.2 (i + 1) (f q.1 q.2))
    refine ⟨(𝒮.sigma 𝒳).image nxt, ?_, fun s hs => ?_⟩
    · rw [card_image_of_injOn, card_sigma, prod_range_succ]
      · calc (∏ a ∈ range i, N a) * N i ≤ 𝒮.card * N i := Nat.mul_le_mul_right _ hS1
          _ = ∑ _s ∈ 𝒮, N i := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum fun s hs => (hf s hs).1
      · rintro ⟨s, X'⟩ hq ⟨s', X''⟩ hq' he
        have ok := hS2 s (mem_sigma.mp hq).1
        have ok' := hS2 s' (mem_sigma.mp hq').1
        have h1 : Function.update s.1 i X' = Function.update s'.1 i X'' := congrArg Prod.fst he
        have h2 : Function.update s.2 (i + 1) (f s X') = Function.update s'.2 (i + 1) (f s' X'') := congrArg Prod.snd he
        have h3 : X' = X'' := by
          have := congrFun h1 i
          rwa [Function.update_self, Function.update_self] at this
        have h4 : s = s' := by
          refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
          · by_cases ha : a = i
            · rw [ha, ok.x_bot i le_rfl, ok'.x_bot i le_rfl]
            · have := congrFun h1 a
              rwa [Function.update_of_ne ha, Function.update_of_ne ha] at this
          · by_cases ha : a = i + 1
            · rw [ha, ok.r_bot _ (Nat.lt_succ_self i), ok'.r_bot _ (Nat.lt_succ_self i)]
            · have := congrFun h2 a
              rwa [Function.update_of_ne ha, Function.update_of_ne ha] at this
        subst h3 h4
        rfl
    · obtain ⟨⟨s, X'⟩, hq, rfl⟩ := mem_image.mp hs
      obtain ⟨hs, hX'⟩ := mem_sigma.mp hq
      simp only at hX'
      have ok := hS2 s hs
      obtain ⟨g1, g2, g3⟩ := (hf s hs).2 X' hX'
      set X₁ := Function.update s.1 i X' with hX₁
      set ρ₁ := Function.update s.2 (i + 1) (f s X') with hρ₁
      have eX : ∀ a < i, s.1 a = X₁ a := fun a ha => (Function.update_of_ne ha.ne _ _).symm
      have eρ : ∀ a ≤ i, s.2 a = ρ₁ a := fun a ha => (Function.update_of_ne (by omega) _ _).symm
      have eX' : X₁ i = X' := Function.update_self _ _ _
      have eρ' : ρ₁ (i + 1) = f s X' := Function.update_self _ _ _
      have l1 := Cont.loc_congr eX eρ ok.loc
      have hloc : K.Loc X₁ ρ₁ (i + 1) := by
        refine ⟨l1.zero, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | h
          · exact l1.layer a h
          · have ha' : a = ⟨i, hi⟩ := Fin.ext h
            subst ha'
            simp only
            rw [eX', ← eρ i le_rfl]
            exact g1
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | h
          · exact l1.le a h
          · rw [h, eX', eρ']
            exact g3.le
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | h
          · exact l1.matching a h
          · rw [h, eρ']
            exact (hAdm _ g2).1
        · rcases Nat.le_succ_iff.mp ha with h | h
          · exact l1.disj a h
          · rw [h, eρ']
            exact (hAdm _ g2).2
      have hinv : K.Inv X₁ ρ₁ (i + 1) := by
        refine Cont.inv_succ hi hloc (Cont.inv_congr eX eρ ok.inv) ?_
        unfold Cont.yy
        rw [← Cont.pairs_congr eX eρ hi, eX', eρ', ← eρ i le_rfl]
        exact g3
      refine ⟨hloc, hinv, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
      · change Adm (ρ₁ a)
        rcases Nat.le_succ_iff.mp ha with h | h
        · rw [← eρ a h]
          exact ok.adm a h
        · rw [h, eρ']
          exact g2
      · change X₁ a = ⊥
        rw [hX₁, Function.update_of_ne (by omega)]
        exact ok.x_bot a (by omega)
      · change ρ₁ a = ⊥
        rw [hρ₁, Function.update_of_ne (by omega)]
        exact ok.r_bot a (by omega)

/-- The number of the graphs with few edges. -/
lemma few_edges (t : ℕ) : (univ.filter fun R : SimpleGraph (V d) => R ≤ Q d ∧ R.edgeSet.ncard ≤ t).card ≤
    ∑ j ∈ range (t + 1), (d * 2 ^ d).choose j := by
  have hE : (Q d).edgeFinset.card ≤ d * 2 ^ d := by
    have h1 : 2 * (Q d).edgeFinset.card = d * 2 ^ d := by
      rw [← sum_degrees_eq_twice_card_edges]
      have h2 (v : V d) : (Q d).degree v = d := by
        have := Gray3.Q_degree d v
        rw [← card_neighborFinset_eq_degree]
        convert this using 2
        ext w
        simp
      simp_rw [h2]
      simp [Fintype.card_bool, mul_comm]
    omega
  have h1 : (univ.filter fun R : SimpleGraph (V d) => R ≤ Q d ∧ R.edgeSet.ncard ≤ t).card ≤
      ((range (t + 1)).biUnion fun j => (Q d).edgeFinset.powersetCard j).card := by
    refine card_le_card_of_injOn (fun R => R.edgeFinset) (fun R hR => ?_) fun R _ R' _ h => edgeFinset_inj.mp h
    obtain ⟨h1, h2⟩ := (mem_filter.mp hR).2
    refine mem_biUnion.mpr ⟨R.edgeFinset.card, mem_range.mpr ?_, mem_powersetCard.mpr ⟨edgeFinset_mono h1, rfl⟩⟩
    rw [Set.ncard_eq_toFinset_card'] at h2
    exact Nat.lt_succ_of_le h2
  refine h1.trans (card_biUnion_le.trans (sum_le_sum fun j _ => ?_))
  rw [card_powersetCard]
  exact Nat.choose_le_choose j hE

/-- **Section 10**, the construction and its decoding. -/
theorem gluing : Gluing := by
  intro b hb
  obtain ⟨φ, a₀, hφ⟩ := exists_numb (by omega : 2 ≤ b)
  obtain ⟨m1, m2, m3⟩ := pairs_count φ (by omega)
  refine ⟨mm φ, II φ, m1, m2, m3, II_sum φ, ?_⟩
  intro d hd t M N 𝒞 h𝒞
  have hn0 : 0 < 2 ^ b - 4 := by
    have : 2 ^ 3 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    omega
  -- the graph on the layers
  let T : SimpleGraph (Fin (2 ^ b - 4) ⊕ V 2) := (Q b).comap φ
  let N' : ℕ → ℕ := fun a => if h : a < 2 ^ b - 4 then N ⟨a, h⟩ else 1
  -- the choices for every set of contacts
  have hst : ∀ c : Fin (mm φ) → Finset (V d), ∃ 𝒮 : Finset (St d), c ∈ 𝒞 →
      ∏ a, N a ≤ 𝒮.card ∧ ∃ hc : (∀ i j, i ≠ j → Disjoint (c i) (c j)), ∀ s ∈ 𝒮,
        (toCont φ c hc).Loc s.1 s.2 (2 ^ b - 4) ∧ (toCont φ c hc).Inv s.1 s.2 (2 ^ b - 4) ∧
        (∀ a, 2 ^ b - 4 ≤ a → s.1 a = ⊥) ∧ (∀ a, 2 ^ b - 4 < a → s.2 a = ⊥) ∧
        (∀ a ≤ 2 ^ b - 4, s.2 a ≤ Q d ∧ (s.2 a).edgeSet.ncard ≤ t) ∧ M ≤ (GrayFold.Ports.required (Q d) (s.2 (2 ^ b - 4)) a₀).ncard := by
    intro c
    by_cases hcC : c ∈ 𝒞
    swap
    · exact ⟨∅, fun h => absurd h hcC⟩
    obtain ⟨hc, Adm, hA0, hA, hLC⟩ := h𝒞 c hcC
    obtain ⟨𝒮, h1, h2⟩ := exists_states (toCont φ c hc) Adm hA0
      (fun R hR => ⟨(hA R hR).2.1, by rw [toCont_all]; exact (hA R hR).2.2.1⟩) N'
      (fun a => by
        rw [toCont_all, toCont_holes]
        have : N' a.val = N a := dite_eq_left a.isLt
        rw [this]
        exact hLC a) (2 ^ b - 4) le_rfl
    refine ⟨𝒮, fun _ => ⟨?_, hc, fun s hs => ?_⟩⟩
    · refine le_trans (le_of_eq ?_) h1
      rw [← Fin.prod_univ_eq_prod_range]
      refine prod_congr rfl fun a _ => ?_
      have : N' a.val = N a := dite_eq_left a.isLt
      exact this.symm
    · have ok := h2 s hs
      refine ⟨ok.loc, ok.inv, ok.x_bot, ok.r_bot, fun a ha => ⟨(hA _ (ok.adm a ha)).1, (hA _ (ok.adm a ha)).2.2.2.1⟩, ?_⟩
      exact (hA _ (ok.adm _ le_rfl)).2.2.2.2 (Cont.last_ne hn0 ok.inv) a₀
  choose 𝒮 h𝒮 using hst
  -- the final cycles
  let req (s : St d) : Finset (Finset (Sym2 (V d × V 2))) := (Set.toFinite (GrayFold.Ports.required (Q d) (s.2 (2 ^ b - 4)) a₀)).toFinset
  let 𝒯 := 𝒞.sigma fun c => (𝒮 c).sigma req
  have hcard : 𝒞.card * (∏ a, N a) * M ≤ 𝒯.card := by
    rw [card_sigma, mul_assoc, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun c hc => ?_
    obtain ⟨h1, _, h2⟩ := h𝒮 c hc
    rw [card_sigma]
    refine (Nat.mul_le_mul_right M h1).trans ?_
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun s hs => ?_
    refine (h2 s hs).2.2.2.2.2.trans (le_of_eq ?_)
    exact Set.ncard_eq_toFinset_card _
  -- the final graph of a choice
  have hham : ∀ q : (Σ _ : Fin (mm φ) → Finset (V d), Σ _ : St d, Finset (Sym2 (V d × V 2))), q ∈ 𝒯 →
      ∃ hc : (∀ i j, i ≠ j → Disjoint (q.1 i) (q.1 j)), ∃ E ∈ hamCycleSet (Q d □ T),
        ∀ e, e ∈ E ↔ e ∈ ((toCont φ q.1 hc).fin q.2.1.1 q.2.1.2 a₀ (graphE q.2.2)).edgeSet := by
    rintro ⟨c, s, F⟩ hq
    obtain ⟨hc, hq⟩ := mem_sigma.mp hq
    obtain ⟨hs, hF⟩ := mem_sigma.mp hq
    simp only at hs hF
    obtain ⟨_, hcd, h2⟩ := h𝒮 c hc
    obtain ⟨hL, hI, _, _, _, _⟩ := h2 s hs
    obtain ⟨hF1, hF2⟩ := (Set.Finite.mem_toFinset _).mp hF
    obtain ⟨g1, g2, g3, g4⟩ := graph_of_ham hF1
    have hFR : ∀ u w, (s.2 (2 ^ b - 4)).Adj u w → (graphE F).Adj (u, a₀) (w, a₀) := fun u w huw => (g1 _ _).mp (hF2 s(u, w) huw)
    refine ⟨hcd, ham_of_graph ?_ (Cont.deg_fin hL g3 hFR hn0) (Cont.conn_fin hn0 hL hI g4) (fun _ => false, .inr a₀)⟩
    refine Cont.fin_le hL T g2 (fun a a' v hv => toCont_adj hv) (fun a a' h => hφ.step a a' h) (fun a h => hφ.last a h) hφ.sq
  choose! hdis E hE hE' using hham
  let 𝓡 := univ.filter fun R : SimpleGraph (V d) => R ≤ Q d ∧ R.edgeSet.ncard ≤ t
  let 𝓗 := (Set.toFinite (hamCycleSet (Q d □ T))).toFinset
  have hmap : 𝒯.card ≤ ((Fintype.piFinset fun _ : Fin (2 ^ b - 4) => 𝓡) ×ˢ 𝓗).card := by
    refine card_le_card_of_injOn (fun q => (fun a => q.2.1.2 (a.val + 1), E q)) (fun q hq => ?_) fun q hq q' hq' he => ?_
    · refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun a => ?_, (Set.Finite.mem_toFinset _).mpr (hE q hq)⟩
      obtain ⟨hc, hq1⟩ := mem_sigma.mp hq
      obtain ⟨hs, _⟩ := mem_sigma.mp hq1
      obtain ⟨_, _, h2⟩ := h𝒮 q.1 hc
      obtain ⟨_, _, _, _, h5, _⟩ := h2 q.2.1 hs
      exact mem_filter.mpr ⟨mem_univ _, h5 (a.val + 1) a.isLt⟩
    · have hd1 := hE' q hq
      have hd2 := hE' q' hq'
      obtain ⟨c, s, F⟩ := q
      obtain ⟨c', s', F'⟩ := q'
      have e1 : (fun a : Fin (2 ^ b - 4) => s.2 (a.val + 1)) = fun a => s'.2 (a.val + 1) := congrArg Prod.fst he
      have e2 : E ⟨c, s, F⟩ = E ⟨c', s', F'⟩ := congrArg Prod.snd he
      obtain ⟨hc, hq1⟩ := mem_sigma.mp hq
      obtain ⟨hs, hF⟩ := mem_sigma.mp hq1
      obtain ⟨hc', hq1'⟩ := mem_sigma.mp hq'
      obtain ⟨hs', hF'⟩ := mem_sigma.mp hq1'
      simp only at hc hs hF hc' hs' hF' hd1 hd2
      obtain ⟨_, _, h2⟩ := h𝒮 c hc
      obtain ⟨_, _, h2'⟩ := h𝒮 c' hc'
      obtain ⟨hL, _, hXb, hρb, _, _⟩ := h2 s hs
      obtain ⟨hL', _, hXb', hρb', _, _⟩ := h2' s' hs'
      obtain ⟨hF1, hF2⟩ := (Set.Finite.mem_toFinset _).mp hF
      obtain ⟨hF1', hF2'⟩ := (Set.Finite.mem_toFinset _).mp hF'
      obtain ⟨g1, _, _, _⟩ := graph_of_ham hF1
      obtain ⟨g1', _, _, _⟩ := graph_of_ham hF1'
      -- the matchings
      have hρ : s.2 = s'.2 := by
        funext a
        rcases Nat.eq_zero_or_pos a with h0 | h0
        · rw [h0, hL.zero, hL'.zero]
        · rcases Nat.lt_or_ge (2 ^ b - 4) a with h1 | h1
          · rw [hρb a h1, hρb' a h1]
          · have := congrFun e1 ⟨a - 1, by omega⟩
            simpa only [Nat.sub_add_cancel h0] using this
      -- the final graph
      have hfin : ∀ x y, ((toCont φ c (hdis _ hq)).fin s.1 s.2 a₀ (graphE F)).Adj x y ↔
          ((toCont φ c' (hdis _ hq')).fin s'.1 s'.2 a₀ (graphE F')).Adj x y := by
        intro x y
        have h3 := hd1 s(x, y)
        have h4 := hd2 s(x, y)
        rw [e2] at h3
        exact h3.symm.trans h4
      have hcc : c = c' := by
        funext i
        have k1 := toCont_get (φ := φ) (c := c) (hc := hdis _ hq) i
        have k2 := toCont_get (φ := φ) (c := c') (hc := hdis _ hq') i
        refine k1.symm.trans (Eq.trans ?_ k2)
        ext v
        rw [Cont.decode_C (a₀ := a₀) (F := graphE F) hL, Cont.decode_C (a₀ := a₀) (F := graphE F') hL', hfin, hρ]
      subst hcc
      have hXX : s.1 = s'.1 := by
        funext a
        rcases Nat.lt_or_ge a (2 ^ b - 4) with h1 | h1
        · ext u w
          have h3 := Cont.decode_X (a₀ := a₀) (F := graphE F) hL ⟨a, h1⟩ u w
          have h4 := Cont.decode_X (a₀ := a₀) (F := graphE F') hL' ⟨a, h1⟩ u w
          simp only at h3 h4
          rw [h3, h4, hfin, hρ]
        · rw [hXb a h1, hXb' a h1]
      have hss : s = s' := Prod.ext hXX hρ
      subst hss
      have hFF : F = F' := by
        ext e
        induction e with | _ x y
        rw [g1, g1']
        obtain ⟨u, i⟩ := x
        obtain ⟨w, j⟩ := y
        rw [Cont.decode_F (K := toCont φ c (hdis _ hq)) (X := s.1) (fun u w huw => (g1 _ _).mp (hF2 s(u, w) huw)),
          Cont.decode_F (K := toCont φ c (hdis _ hq')) (X := s.1) (fun u w huw => (g1' _ _).mp (hF2' s(u, w) huw)), hfin]
      subst hFF
      rfl
  refine hcard.trans (hmap.trans ?_)
  rw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left (few_edges t) _) ?_
  have h1 : 𝓗.card = (hamCycleSet (Q d □ T)).ncard := (Set.ncard_eq_toFinset_card _).symm
  rw [h1]
  exact Gray3.ham_le_of_iso ((Gray3.boxIso (RelIso.refl _) (SimpleGraph.Iso.comap φ (Q b))).trans (Gray3.appendIso d b))

end GrayFine.Glue
