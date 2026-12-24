module

public import GrayFine.Room.Choice

/-!
# From a good choice to a graph

The graph of a choice without bad events has the degrees required in Lemma 5.1, and the bounds (5.3).
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V FinProd)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Sat

variable {d : ℕ} {B H S : Finset (V d)} {hne : ∀ v, (allow B S v).Nonempty}

/-- The graph of a choice. -/
def graphOf (ω : (slotsP B H S hne).Outcome) : SimpleGraph (V d) where
  Adj u w := ∃ s : Sl B H, (u = s.v ∧ w = endp ω s) ∨ (w = s.v ∧ u = endp ω s)
  symm := ⟨fun _ _ ⟨s, h⟩ => ⟨s, h.symm⟩⟩
  loopless := ⟨fun u ⟨s, h⟩ => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact (endp_notMem ω s).1 (h2 ▸ h1 ▸ s.mem)⟩

/-- No bad event. -/
structure Good (lam₁ lam₂ : ℝ) (ω : (slotsP B H S hne).Outcome) : Prop where
  inj : ∀ s t : Sl B H, endp ω s = endp ω t → s = t
  ends : ∀ x, ((univ.filter fun s : Sl B H => (Q d).Adj (endp ω s) x).card : ℝ) ≤ lam₁
  edges : ∀ x i, ((univ.filter fun s : Sl B H => (ω s).1 = i ∧ nearBy x i s.v).card : ℝ) ≤ lam₂

lemma good_of {lam₁ lam₂ : ℝ} {ω : (slotsP B H S hne).Outcome} (h : ∀ e, ¬ bad lam₁ lam₂ e ω) : Good lam₁ lam₂ ω where
  inj s t hst := by
    by_contra hne
    exact h (.inl (s, t)) ⟨hne, hst⟩
  ends x := (not_le.mp (h (.inr (.inl x)))).le
  edges x i := (not_le.mp (h (.inr (.inr (x, i))))).le

variable {lam₁ lam₂ : ℝ} {ω : (slotsP B H S hne).Outcome}

lemma adj_mem {u w : V d} (h : (graphOf ω).Adj u w) (hu : u ∈ B) : ∃ s : Sl B H, u = s.v ∧ w = endp ω s := by
  obtain ⟨s, h | h⟩ := h
  · exact ⟨s, h⟩
  · exact absurd (h.2 ▸ hu) (endp_notMem ω s).1

lemma adj_notMem {u w : V d} (h : (graphOf ω).Adj u w) (hu : u ∉ B) : ∃ s : Sl B H, w = s.v ∧ u = endp ω s := by
  obtain ⟨s, h | h⟩ := h
  · exact absurd (h.1 ▸ s.mem) hu
  · exact ⟨s, h⟩

/-- The first slot of a vertex. -/
def slot₀ (H : Finset (V d)) (v : V d) (hv : v ∈ B) : Sl B H := ⟨(v, false), hv, fun _ => rfl⟩

/-- The second slot. -/
def slot₁ (v : V d) (hv : v ∈ B) (hH : v ∉ H) : Sl B H := ⟨(v, true), hv, fun h => absurd h hH⟩

lemma slot_cases (s : Sl B H) : s = slot₀ H s.v s.mem ∨ ∃ h : s.v ∉ H, s = slot₁ s.v s.mem h := by
  obtain ⟨⟨v, b⟩, hv, hb⟩ := s
  cases b with
  | false => exact Or.inl rfl
  | true =>
    right
    have hH : v ∉ H := fun h => by simpa using hb h
    exact ⟨hH, rfl⟩

theorem good_saturates (hG : Good lam₁ lam₂ ω) (hSB : Disjoint S B) : Saturates B H S (graphOf ω) where
  le u w := by
    rintro ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact RuskeySavage.adj_flip _ _
    · exact (RuskeySavage.adj_flip _ _).symm
  one u w := by
    rintro ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact iff_of_true s.mem (endp_notMem ω s).1
    · exact iff_of_false (endp_notMem ω s).1 fun h => h s.mem
  degB v hv := by
    split
    · next hH =>
      have h1 : (graphOf ω).neighborSet v = {endp ω (slot₀ H v hv)} := by
        ext w
        constructor
        · intro h
          obtain ⟨s, rfl, rfl⟩ := adj_mem h hv
          rcases slot_cases s with h' | ⟨h', _⟩
          · exact congrArg (endp ω) h'
          · exact absurd hH h'
        · rintro rfl
          exact ⟨slot₀ H v hv, Or.inl ⟨rfl, rfl⟩⟩
      rw [deg, h1, Set.ncard_singleton]
    · next hH =>
      have h1 : (graphOf ω).neighborSet v = {endp ω (slot₀ H v hv), endp ω (slot₁ v hv hH)} := by
        ext w
        constructor
        · intro h
          obtain ⟨s, rfl, rfl⟩ := adj_mem h hv
          rcases slot_cases s with h' | ⟨h', h''⟩
          · exact Or.inl (congrArg (endp ω) h')
          · exact Or.inr (congrArg (endp ω) h'')
        · rintro (rfl | rfl)
          · exact ⟨slot₀ H v hv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨slot₁ v hv hH, Or.inl ⟨rfl, rfl⟩⟩
      rw [deg, h1, Set.ncard_pair]
      intro h
      have h2 := congrArg (fun s : Sl B H => s.1.2) (hG.inj _ _ h)
      simp [slot₀, slot₁] at h2
  deg_le v hv := by
    rw [deg, Set.ncard_le_one (Set.toFinite _)]
    intro a ha b hb
    obtain ⟨s, rfl, h1⟩ := adj_notMem ha hv
    obtain ⟨t, rfl, h2⟩ := adj_notMem hb hv
    rw [hG.inj s t (h1.symm.trans h2)]
  degS v hv := by
    have hvB : v ∉ B := Finset.disjoint_left.mp hSB hv
    rw [deg, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨s, rfl, h⟩ := adj_notMem hw hvB
    exact (endp_notMem ω s).2 (h ▸ hv)

lemma mem_other {v : V d} (h : v ∈ other B (graphOf ω)) : ∃ s : Sl B H, v = endp ω s := by
  obtain ⟨h1, h2⟩ := mem_sdiff.mp h
  obtain ⟨w, hw⟩ := (mem_filter.mp h1).2
  obtain ⟨s, _, h⟩ := adj_notMem hw h2
  exact ⟨s, h⟩

/-- The number of ends near a vertex. -/
lemma other_nbrs (hG : Good lam₁ lam₂ ω) (x : V d) : ((nbrs (other B (graphOf ω)) x).card : ℝ) ≤ lam₁ := by
  refine le_trans ?_ (hG.ends x)
  rcases (nbrs (other B (graphOf ω)) x).eq_empty_or_nonempty with h0 | ⟨i₀, hi₀⟩
  · rw [h0, card_empty]
    simp
  haveI : Nonempty (Sl B H) := ⟨(mem_other (mem_filter.mp hi₀).2).choose⟩
  have hex : ∀ i ∈ nbrs (other B (graphOf ω)) x, ∃ s : Sl B H, bitFlip i x = endp ω s := fun i hi =>
    mem_other (mem_filter.mp hi).2
  choose! f hf using hex
  refine Nat.cast_le.mpr (card_le_card_of_injOn f (fun i hi => mem_filter.mpr ⟨mem_univ _, ?_⟩) fun i hi j hj h => ?_)
  · rw [← hf i hi]
    exact (RuskeySavage.adj_flip i x).symm
  · have h1 := hf i hi
    rw [h, ← hf j hj] at h1
    exact RuskeySavage.flip_inj_left h1

/-! ### Averages of the indicator -/

lemma comm_eq (x u : V d) : ((univ.filter fun q : Fin d × Fin d => bitFlip q.1 (bitFlip q.2 x) = u).card) = comm x u := by
  unfold comm
  refine card_bij (fun q _ => q.2) (fun q hq => ?_) (fun q hq q' hq' h => ?_) fun i hi => ?_
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← (mem_filter.mp hq).2]
    exact RuskeySavage.adj_flip _ _
  · have h1 := (mem_filter.mp hq).2.trans (mem_filter.mp hq').2.symm
    rw [h] at h1
    exact Prod.ext (RuskeySavage.flip_inj_left h1) h
  · obtain ⟨j, hj⟩ := RuskeySavage.adj_iff_flip.mp (mem_filter.mp hi).2
    exact ⟨(j, i), mem_filter.mpr ⟨mem_univ _, hj.symm⟩, rfl⟩

/-- The double sum over the directions, as a sum over the vertices. -/
lemma double_sum (g : V d → ℝ) (x : V d) : ∑ j, ∑ k, g (bitFlip j (bitFlip k x)) = ∑ u, (comm x u : ℝ) * g u := by
  rw [← Fintype.sum_prod_type' (f := fun j k => g (bitFlip j (bitFlip k x))),
    ← sum_fiberwise (s := univ) (g := fun q : Fin d × Fin d => bitFlip q.1 (bitFlip q.2 x))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2], sum_const, nsmul_eq_mul, comm_eq]

lemma indE_nonneg (X : SimpleGraph (V d)) (v : V d) (i : Fin d) : 0 ≤ indE X v i := by unfold indE; split <;> norm_num

/-- The second average of the indicator. -/
lemma second_average (hd : 0 < d) (hG : Good lam₁ lam₂ ω) (x : V d) (i : Fin d) :
    av (av (indE (graphOf ω))) x i ≤ indE (graphOf ω) x i / d + 4 * lam₂ / d ^ 2 := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  set g : V d → ℝ := fun u => indE (graphOf ω) u i
  have h1 : av (av (indE (graphOf ω))) x i = (∑ u, (comm x u : ℝ) * g u) / d ^ 2 := by
    rw [← double_sum, sum_comm]
    unfold av
    rw [← sum_div, div_div, pow_two]
  have h2 : ∑ u, (comm x u : ℝ) * g u ≤ d * g x + 4 * lam₂ := by
    rw [← add_sum_erase univ _ (mem_univ x)]
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast comm_le x x) (indE_nonneg _ _ _)
    · set U := (univ.erase x).filter fun u => 0 < comm x u ∧ (graphOf ω).Adj u (bitFlip i u)
      have h3 : ∑ u ∈ univ.erase x, (comm x u : ℝ) * g u ≤ 2 * U.card := by
        have h4 : ∀ u ∈ univ.erase x, (comm x u : ℝ) * g u ≤ if 0 < comm x u ∧ (graphOf ω).Adj u (bitFlip i u) then 2 else 0 := by
          intro u hu
          have h5 : (comm x u : ℝ) ≤ 2 := by exact_mod_cast comm_le_two (ne_of_mem_erase hu).symm
          simp only [g, indE]
          by_cases ha : (graphOf ω).Adj u (bitFlip i u)
          · rw [ite_eq_left ha, mul_one]
            by_cases hc : 0 < comm x u
            · rw [ite_eq_left ⟨hc, ha⟩]; exact h5
            · rw [Nat.eq_zero_of_not_pos hc, Nat.cast_zero]; split <;> norm_num
          · rw [ite_eq_right ha, mul_zero]; split <;> norm_num
        refine (sum_le_sum h4).trans_eq ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have h5 : (U.card : ℝ) ≤ 2 * lam₂ := by
        have hex : ∀ u ∈ U, ∃ s : Sl B H, (ω s).1 = i ∧ (u = s.v ∨ u = bitFlip i s.v) ∧ nearBy x i s.v := by
          intro u hu
          obtain ⟨hu, hc, s, h | h⟩ := mem_filter.mp hu
          · have h6 : (ω s).1 = i := by
              have := h.2
              rw [h.1] at this
              exact (RuskeySavage.flip_inj_left this).symm
            exact ⟨s, h6, Or.inl h.1, Or.inl ⟨h.1 ▸ ne_of_mem_erase hu, h.1 ▸ hc⟩⟩
          · have h7 : u = bitFlip i s.v := by rw [← h.1, RuskeySavage.flip_flip]
            have h6 : (ω s).1 = i := by
              have := h.2
              rw [h7] at this
              exact (RuskeySavage.flip_inj_left this).symm
            exact ⟨s, h6, Or.inr h7, Or.inr ⟨h7 ▸ ne_of_mem_erase hu, h7 ▸ hc⟩⟩
        have h7 := hG.edges x i
        rcases U.eq_empty_or_nonempty with h0 | ⟨u₀, hu₀⟩
        · rw [h0, card_empty, Nat.cast_zero]
          have := (Nat.cast_nonneg _).trans h7
          linarith
        haveI : Nonempty (Sl B H) := ⟨(hex u₀ hu₀).choose⟩
        choose! f hf using hex
        have h6 : U.card ≤ 2 * (univ.filter fun s : Sl B H => (ω s).1 = i ∧ nearBy x i s.v).card := by
          refine card_le_mul_card_image_of_maps_to (f := f) (fun u hu => mem_filter.mpr ⟨mem_univ _, (hf u hu).1, (hf u hu).2.2⟩) 2 ?_
          intro s _
          refine (card_le_card (t := {s.v, bitFlip i s.v}) fun u hu => ?_).trans card_le_two
          obtain ⟨hu, h7⟩ := mem_filter.mp hu
          have := (hf u hu).2.1
          rw [h7] at this
          simpa using this
        have h8 : (U.card : ℝ) ≤ 2 * (univ.filter fun s : Sl B H => (ω s).1 = i ∧ nearBy x i s.v).card := by exact_mod_cast h6
        linarith
      linarith
  rw [h1]
  refine (div_le_div_of_nonneg_right h2 (by positivity)).trans_eq ?_
  simp only [g]
  field_simp

/-- The third average of the indicator. -/
theorem third_average (hd : 0 < d) (hG : Good lam₁ lam₂ ω) {b : ℝ} (hb : ∀ v, ((nbrs B v).card : ℝ) ≤ b) (x : V d) (i : Fin d) :
    |av (av (av (indE (graphOf ω)))) x i| ≤ (b + lam₁ + 4 * lam₂) / d ^ 2 := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hav (y : Field d) (hy : ∀ v i, 0 ≤ y v i) : ∀ v i, 0 ≤ av y v i := fun v i =>
    div_nonneg (sum_nonneg fun j _ => hy _ _) hdr.le
  rw [abs_of_nonneg (hav _ (hav _ (hav _ (indE_nonneg _))) x i)]
  have h1 : av (av (av (indE (graphOf ω)))) x i ≤
      (∑ j, (indE (graphOf ω) (bitFlip j x) i / d + 4 * lam₂ / d ^ 2)) / d := by
    change (∑ j, av (av (indE (graphOf ω))) (bitFlip j x) i) / d ≤ _
    refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => second_average hd hG _ _) hdr.le
  refine h1.trans ?_
  have h2 : ∑ j, indE (graphOf ω) (bitFlip j x) i ≤ b + lam₁ := by
    have h3 : ∑ j, indE (graphOf ω) (bitFlip j x) i ≤ (nbrs B x).card + (nbrs (other B (graphOf ω)) x).card := by
      have h4 (j : Fin d) : indE (graphOf ω) (bitFlip j x) i ≤
          (if bitFlip j x ∈ B then 1 else 0) + if bitFlip j x ∈ other B (graphOf ω) then 1 else 0 := by
        unfold indE
        by_cases ha : (graphOf ω).Adj (bitFlip j x) (bitFlip i (bitFlip j x))
        · rw [ite_eq_left ha]
          by_cases hB : bitFlip j x ∈ B
          · rw [ite_eq_left hB]; split <;> norm_num
          · have : bitFlip j x ∈ other B (graphOf ω) := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, _, ha⟩, hB⟩
            rw [ite_eq_right hB, ite_eq_left this]
            norm_num
        · rw [ite_eq_right ha]
          split <;> split <;> norm_num
      refine (sum_le_sum fun j _ => h4 j).trans_eq ?_
      rw [sum_add_distrib, sum_boole, sum_boole]
      rfl
    linarith [hb x, other_nbrs hG x]
  rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5 : (∑ j, indE (graphOf ω) (bitFlip j x) i) / d + d * (4 * lam₂ / d ^ 2) ≤ (b + lam₁) / d + d * (4 * lam₂ / d ^ 2) := by
    gcongr
  refine (div_le_div_of_nonneg_right h5 hdr.le).trans_eq ?_
  field_simp

/-! ### Counting the graphs -/

/-- The direction of a slot. -/
def dirOf (ω : (slotsP B H S hne).Outcome) (s : Sl B H) : Fin d := (ω s).1

/-- The order of the two directions of a vertex. -/
def orders (ω : (slotsP B H S hne).Outcome) (v : {v // v ∈ B \ H}) : Bool :=
  decide (dirOf ω (slot₀ H v.1 (mem_sdiff.mp v.2).1) < dirOf ω (slot₁ v.1 (mem_sdiff.mp v.2).1 (mem_sdiff.mp v.2).2))

/-- A choice is determined by its graph and by the orders. -/
lemma graph_orders {ω ω' : (slotsP B H S hne).Outcome} (hG : Good lam₁ lam₂ ω) (hG' : Good lam₁ lam₂ ω')
    (h : graphOf ω = graphOf ω') (ho : orders ω = orders ω') : ω = ω' := by
  have key (s : Sl B H) : ∃ t : Sl B H, t.v = s.v ∧ dirOf ω s = dirOf ω' t := by
    have h1 : (graphOf ω').Adj s.v (endp ω s) := h ▸ ⟨s, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨t, h2, h3⟩ := adj_mem h1 s.mem
    refine ⟨t, h2.symm, ?_⟩
    change bitFlip (dirOf ω s) s.v = bitFlip (dirOf ω' t) t.v at h3
    rw [← h2] at h3
    exact RuskeySavage.flip_inj_left h3
  have hval (s : Sl B H) : dirOf ω s = dirOf ω' s := by
    by_cases hH : s.v ∈ H
    · obtain ⟨t, ht, h1⟩ := key s
      have e1 : s = slot₀ H s.v s.mem := (slot_cases s).resolve_right fun ⟨h, _⟩ => h hH
      have e2 : t = slot₀ H t.v t.mem := (slot_cases t).resolve_right fun ⟨h, _⟩ => h (ht ▸ hH)
      have : t = s := by
        rw [e1, e2]
        exact Subtype.ext (Prod.ext ht rfl)
      rw [h1, this]
    · set v := s.v with hv
      have hvB : v ∈ B := s.mem
      set s₀ : Sl B H := slot₀ H v hvB
      set s₁ : Sl B H := slot₁ v hvB hH
      have hcase (t : Sl B H) (ht : t.v = v) : t = s₀ ∨ t = s₁ := by
        rcases slot_cases t with h' | ⟨h', h''⟩
        · left
          rw [h']
          exact Subtype.ext (Prod.ext ht rfl)
        · right
          rw [h'']
          exact Subtype.ext (Prod.ext ht rfl)
      have hne01 : s₀ ≠ s₁ := fun h => by
        have := congrArg (fun s : Sl B H => s.1.2) h
        simp [s₀, s₁, slot₀, slot₁] at this
      have hdist {ω : (slotsP B H S hne).Outcome} (hG : Good lam₁ lam₂ ω) : dirOf ω s₀ ≠ dirOf ω s₁ := fun h =>
        hne01 (hG.inj s₀ s₁ (by
          change bitFlip (dirOf ω s₀) v = bitFlip (dirOf ω s₁) v
          rw [h]))
      have a := hdist hG
      have b := hdist hG'
      have hord : decide (dirOf ω s₀ < dirOf ω s₁) = decide (dirOf ω' s₀ < dirOf ω' s₁) :=
        congrFun ho ⟨v, mem_sdiff.mpr ⟨hvB, hH⟩⟩
      rw [decide_eq_decide] at hord
      have k0 : dirOf ω s₀ = dirOf ω' s₀ ∨ dirOf ω s₀ = dirOf ω' s₁ := by
        obtain ⟨t, ht, h1⟩ := key s₀
        rcases hcase t ht with rfl | rfl
        · exact Or.inl h1
        · exact Or.inr h1
      have k1 : dirOf ω s₁ = dirOf ω' s₀ ∨ dirOf ω s₁ = dirOf ω' s₁ := by
        obtain ⟨t, ht, h1⟩ := key s₁
        rcases hcase t ht with rfl | rfl
        · exact Or.inl h1
        · exact Or.inr h1
      have hboth : dirOf ω s₀ = dirOf ω' s₀ ∧ dirOf ω s₁ = dirOf ω' s₁ := by
        rcases k0 with k0 | k0 <;> rcases k1 with k1 | k1
        · exact absurd (k0.trans k1.symm) a
        · exact ⟨k0, k1⟩
        · rw [k0, k1] at hord
          rcases lt_or_gt_of_ne b with h' | h'
          · exact absurd (hord.mpr h') (lt_asymm h')
          · exact absurd (hord.mp h') (lt_asymm h')
        · exact absurd (k0.trans k1.symm) a
      rcases hcase s rfl with h' | h'
      · rw [h']; exact hboth.1
      · rw [h']; exact hboth.2
  funext s
  exact Subtype.ext (hval s)

/-- The number of graphs. -/
theorem graphs_card (𝒪 : Finset (slotsP B H S hne).Outcome) (hO : ∀ ω ∈ 𝒪, Good lam₁ lam₂ ω) :
    𝒪.card ≤ (𝒪.image graphOf).card * 2 ^ (B \ H).card := by
  have h1 : 𝒪.card ≤ ((𝒪.image graphOf) ×ˢ (univ : Finset ({v // v ∈ B \ H} → Bool))).card := by
    refine card_le_card_of_injOn (fun ω => (graphOf ω, orders ω)) (fun ω hω => ?_) fun ω hω ω' hω' h => ?_
    · exact mem_product.mpr ⟨mem_image_of_mem _ hω, mem_univ _⟩
    · exact graph_orders (hO ω hω) (hO ω' hω') (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine h1.trans (le_of_eq ?_)
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

end GrayFine.Sat
