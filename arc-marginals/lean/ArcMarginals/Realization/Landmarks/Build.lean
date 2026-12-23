module

public import ArcMarginals.Realization.Landmarks.Sectors

@[expose] public section

/-!
# The frame, from one sector per level
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 800000

namespace Realization.Landmarks

open Finset Toolbox Toolbox.Landmarks Filter Topology

noncomputable section

open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k n : ℕ} [NeZero k]
  {lev : ι → ZMod k} {R : Finset (ι × ι)} {Ps : ι → ι → ℝ}

abbrev SCirc (lev : ι → ZMod k) (R : Finset (ι × ι)) := Σ s : ZMod k, Circuit (SRow lev R s)

variable (W : PartialWiring lev R) (Fw : FreeWeights lev R Ps)

include W Fw in
lemma frame_exists {B D C₁ C₂ c ε e Cm : ℝ} {Lm : ℝ → ℝ → ℝ} {nm : ℝ → ℝ → ℕ} (C20 : 0 ≤ C₂)
    (ε0 : 0 ≤ ε)
    (O : ∀ s : ZMod k, SecOut (sW lev R Ps s) n B D C₁ C₂ c ε e Cm Lm nm) :
    ∃ F : Frame ι (SCirc lev R) n k, F.P = Ps ∧ F.ex = (fun x => x ∈ exits R) ∧
      F.en = (fun y => y ∈ entries R) ∧ F.C₂ = C₂ ∧ F.L = circL B D n ∧ F.N = ⌊(n : ℝ) ^ C₁⌋₊ ∧
      F.Om = Om R Ps ∧ (∀ w ∈ F.Om, F.mu w = law W (fun s => (O s).ν) w) ∧
      (∀ d x, x ∈ F.U d → ¬ F.ex x) ∧
      ∀ w ∈ F.Om, ∀ S : Finset ι, (S.card : ℝ) ≤ (n : ℝ) ^ e → ∃ Ex : Finset ι,
        (Ex.card : ℝ) ≤ ε * S.card ∧
        (∀ u, ¬ F.ex u → u ∉ Ex → ∀ v, v ∉ Ex → c * F.P u (w v) ≤
          ∑ e ∈ univ.filter (fun e => u ∈ F.rows e ∧ F.sg e u = v ∧
            ∀ y ∈ F.rows e, y ∈ S → y = u ∨ y = v), F.K w e) ∧
        ∀ u, ¬ F.ex u → u ∉ Ex → ∑ v ∈ S ∪ Ex, F.P u (w v) ≤ 1 / 2 := by
  set N := ⌊(n : ℝ) ^ C₁⌋₊ with hN
  have leN : ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ C₁ → m ≤ N := fun m h => Nat.le_floor h
  -- membership of a row in a sector
  set In : ZMod k → ι → Prop := fun s x => lev x = s ∧ x ∉ exits R with hIn
  have uniq : ∀ s s' x, In s x → In s' x → s = s' := by
    intro s s' x h h'
    rw [← h.1, ← h'.1]
  set sg : SCirc lev R → Equiv.Perm ι := fun c => Equiv.Perm.ofSubtype c.2.σ with hsg
  set rows : SCirc lev R → Finset ι := fun c =>
    c.2.rows.map (Function.Embedding.subtype _) with hrows
  set U : SCirc lev R → Finset ι := fun c =>
    ((O c.1).Us c.2).map (Function.Embedding.subtype _) with hU
  set K : Equiv.Perm ι → SCirc lev R → ℝ := fun w c =>
    if h : w ∈ Om R Ps then (O c.1).K (mt W Fw h c.1) c.2 else 0 with hK
  set mu : Equiv.Perm ι → ℝ := fun w => if h : w ∈ Om R Ps then ∏ s, (O s).ν (mt W Fw h s) else 1
    with hmu
  have memrows : ∀ c x, x ∈ rows c ↔ ∃ h : In c.1 x, (⟨x, h⟩ : SRow lev R c.1) ∈ c.2.rows := by
    intro c x
    simp only [hrows, Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨y, hy⟩, h, rfl⟩; exact ⟨hy, h⟩
    · rintro ⟨h, hm⟩; exact ⟨_, hm, rfl⟩
  have memU : ∀ c x, x ∈ U c ↔ ∃ h : In c.1 x,
      (⟨x, h⟩ : SRow lev R c.1) ∈ (O c.1).Us c.2 := by
    intro c x
    simp only [hU, Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨y, hy⟩, h, rfl⟩; exact ⟨hy, h⟩
    · rintro ⟨h, hm⟩; exact ⟨_, hm, rfl⟩
  have sgin : ∀ (c : SCirc lev R) (x : ι) (h : In c.1 x), sg c x = (c.2.σ ⟨x, h⟩).1 :=
    fun c x h => Equiv.Perm.ofSubtype_apply_of_mem c.2.σ h
  have sgno : ∀ (c : SCirc lev R) (x : ι), ¬ In c.1 x → sg c x = x :=
    fun c x h => Equiv.Perm.ofSubtype_apply_of_not_mem c.2.σ h
  have supp : ∀ w (hw : w ∈ Om R Ps) s (u : SRow lev R s),
      sW lev R Ps s u (mt W Fw hw s u) ≠ 0 := fun w hw s u => mt_supp W Fw hw s u
  -- action on the matchings
  have mem_act : ∀ w, ∀ c, K w c ≠ 0 → w ∈ Om R Ps → w * sg c ∈ Om R Ps := by
    intro w c hk hw
    simp only [hK, dif_pos hw] at hk
    have hw' := mem_Om.1 hw
    refine mem_Om.2 ⟨fun q hq => ?_, fun x hx => ?_⟩
    · rw [Equiv.Perm.mul_apply, sgno c q.1 fun h => h.2 (mem_image_of_mem _ hq)]
      exact hw'.1 q hq
    · rw [Equiv.Perm.mul_apply]
      by_cases h : In c.1 x
      · rw [sgin c x h]
        by_cases hm : (⟨x, h⟩ : SRow lev R c.1) ∈ c.2.rows
        · exact (O c.1).nz _ _ hk _ hm
        · rw [circuit_fix c.2 hm]; exact hw'.2 x hx
      · rw [sgno c x h]; exact hw'.2 x hx
  have mat_same : ∀ w (hw : w ∈ Om R Ps) (c : SCirc lev R) (hw' : w * sg c ∈ Om R Ps),
      mt W Fw hw' c.1 = c.2.act (mt W Fw hw c.1) := by
    intro w hw c hw'
    refine Equiv.ext fun u => Subtype.ext ?_
    change w (sg c u.1) = w (c.2.σ u).1
    rw [sgin c u.1 u.2]
  have mat_other : ∀ w (hw : w ∈ Om R Ps) (c : SCirc lev R) (hw' : w * sg c ∈ Om R Ps) (s),
      s ≠ c.1 → mt W Fw hw' s = mt W Fw hw s := by
    intro w hw c hw' s hs
    refine Equiv.ext fun u => Subtype.ext ?_
    change w (sg c u.1) = w u.1
    rw [sgno c u.1 fun h => hs (uniq _ _ _ u.2 h)]
  have inner : ∀ (s : ZMod k) (x : ι) (h : In s x) (f : SCirc lev R → ℝ)
      (Q : SCirc lev R → Prop) [DecidablePred Q] [DecidablePred fun e => Q ⟨s, e⟩],
      (∀ c, Q c → x ∈ rows c) →
      ∑ c ∈ univ.filter Q, f c = ∑ e ∈ univ.filter (fun e => Q ⟨s, e⟩), f ⟨s, e⟩ := by
    intro s x h f Q _ _ hQ
    refine (sum_bij (fun e _ => (⟨s, e⟩ : SCirc lev R)) (fun e he => ?_) (fun a _ b _ e => ?_)
      (fun c hc => ?_) fun _ _ => rfl).symm
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩
    · exact eq_of_heq (Sigma.mk.inj e).2
    · have hq := (mem_filter.1 hc).2
      obtain ⟨hI, _⟩ := (memrows c x).1 (hQ c hq)
      obtain ⟨s', e⟩ := c
      obtain rfl := uniq _ _ _ hI h
      exact ⟨e, mem_filter.2 ⟨mem_univ _, hq⟩, rfl⟩
  have free_in : ∀ x, x ∉ exits R → ∃ s : ZMod k, In s x := fun x hx => ⟨lev x, rfl, hx⟩
  have revs : ∀ c : SCirc lev R, sg ⟨c.1, c.2.rev⟩ = (sg c)⁻¹ := by
    intro c
    change Equiv.Perm.ofSubtype c.2.σ⁻¹ = (Equiv.Perm.ofSubtype c.2.σ)⁻¹
    exact map_inv _ _
  let F : Frame ι (SCirc lev R) n k :=
    { P := Ps
      ex := fun x => x ∈ exits R
      en := fun y => y ∈ entries R
      lev := lev
      Om := Om R Ps
      mu := mu
      K := K
      sg := sg
      rows := rows
      rev := fun c => ⟨c.1, c.2.rev⟩
      U := U
      lvl := fun c => c.1
      L := circL B D n
      N := N
      C₂ := C₂
      C₂0 := C20
      P0 := fun _ _ => Fw.nonneg _ _
      Pex := fun _ _ h => ⟨(Fw.supp _ _ h).2.1, (Fw.supp _ _ h).2.2⟩
      row := fun x => by
        by_cases h : x ∈ exits R
        · refine Or.inr ⟨h, sum_eq_zero fun y _ => ?_⟩
          by_contra c
          exact (Fw.supp _ _ c).2.1 h
        · exact Or.inl (Fw.row x h)
      row1 := fun x h => Fw.row x h
      col := fun y => by
        by_cases h : y ∈ entries R
        · refine le_of_eq_of_le (sum_eq_zero fun x _ => ?_) zero_le_one
          by_contra c
          exact (Fw.supp _ _ c).2.2 h
        · exact (Fw.col y h).le
      col1 := fun y h => Fw.col y h
      levw := fun w hw x => lev_Om W Fw hw x
      exen := fun w hw x => exit_entry W hw x
      mu_pos := fun w hw => by
        simp only [hmu, dif_pos hw]
        exact prod_pos fun s _ => (O s).νpos _ (supp w hw s)
      K0 := fun w c => by
        simp only [hK]; split_ifs
        · exact (O c.1).K0 _ _
        · exact le_rfl
      sg_out := fun c x h => by
        by_cases hI : In c.1 x
        · rw [sgin c x hI, circuit_fix c.2 fun hm => h ((memrows c x).2 ⟨hI, hm⟩)]
        · exact sgno c x hI
      sg_in := fun c x h => by
        obtain ⟨hI, hm⟩ := (memrows c x).1 h
        rw [sgin c x hI]
        exact (memrows c _).2 ⟨(c.2.σ ⟨x, hI⟩).2, circuit_mem c.2 hm⟩
      rows_lev := fun c x h => ((memrows c x).1 h).1.1
      rows_free := fun c x h => ((memrows c x).1 h).1.2
      U_lev := fun c x h => ((memU c x).1 h).1.1
      K_adm := fun w c h => by
        simp only [hK] at h
        split_ifs at h with hw
        · simpa [AdmLength, hrows] using (O c.1).adm _ _ h
        · exact absurd rfl h
      rows_U := fun c h => by
        refine map_subset_map.2 ((O c.1).rowsU c.2 ?_)
        simpa [AdmLength, hrows] using h
      mem_act := fun w hw c h => mem_act w c h hw
      sg_rev := revs
      rows_rev := fun c => rfl
      lvl_rev := fun c => rfl
      U_rev := fun c => by simp only [hU, (O c.1).Urev]
      rev_rev := fun c => by
        obtain ⟨s, e⟩ := c
        refine Sigma.ext rfl (heq_of_eq ?_)
        obtain ⟨σ, r, v⟩ := e
        change Circuit.rev (Circuit.rev ⟨σ, r, v⟩) = ⟨σ, r, v⟩
        simp [Circuit.rev]
      balance := fun w hw c => by
        have hb := (O c.1).bal (mt W Fw hw c.1) c.2 (supp w hw c.1)
        have e1 : K w c = (O c.1).K (mt W Fw hw c.1) c.2 := by simp only [hK, dif_pos hw]
        by_cases hw' : w * sg c ∈ Om R Ps
        swap
        · have h0 : K w c = 0 := by
            by_contra h
            exact hw' (mem_act w c h hw)
          have h1 : K (w * sg c) ⟨c.1, c.2.rev⟩ = 0 := by simp only [hK, dif_neg hw']
          rw [h0, h1, mul_zero, mul_zero]
        have e2 : K (w * sg c) ⟨c.1, c.2.rev⟩ = (O c.1).K (c.2.act (mt W Fw hw c.1)) c.2.rev := by
          simp only [hK, dif_pos hw']
          rw [mat_same w hw c hw']
        have m1 : mu w = (O c.1).ν (mt W Fw hw c.1) *
            ∏ s ∈ univ.erase c.1, (O s).ν (mt W Fw hw s) := by
          simp only [hmu, dif_pos hw]
          exact (mul_prod_erase univ (fun s => (O s).ν (mt W Fw hw s)) (mem_univ c.1)).symm
        have m2 : mu (w * sg c) = (O c.1).ν (c.2.act (mt W Fw hw c.1)) *
            ∏ s ∈ univ.erase c.1, (O s).ν (mt W Fw hw s) := by
          simp only [hmu, dif_pos hw']
          rw [← mul_prod_erase univ (fun s => (O s).ν (mt W Fw hw' s)) (mem_univ c.1),
            mat_same w hw c hw']
          congr 1
          exact prod_congr rfl fun s hs => by rw [mat_other w hw c hw' s (ne_of_mem_erase hs)]
        rw [e1, e2, m1, m2, mul_right_comm, hb]
        ring
      U_card := fun c => by
        simp only [hU, card_map]
        exact leN _ ((O c.1).Ucard _)
      K_loc := fun w hw w' hw' c h => by
        simp only [hK, dif_pos hw, dif_pos hw']
        refine (O c.1).loc _ _ _ (supp w hw c.1) (supp w' hw' c.1) fun u hu => ?_
        refine Subtype.ext ?_
        exact h u.1 ((memU c u.1).2 ⟨u.2, hu⟩)
      near := fun x => univ.biUnion fun s : ZMod k =>
        if h : In s x then ((O s).near ⟨x, h⟩).map (Function.Embedding.subtype _) else ∅
      near_card := fun x => by
        by_cases hx : ∃ s : ZMod k, In s x
        swap
        · rw [show (univ.biUnion fun s : ZMod k => if h : In s x then
              ((O s).near ⟨x, h⟩).map (Function.Embedding.subtype _) else ∅) = ∅ from ?_]
          · exact Nat.zero_le _
          refine eq_empty_of_forall_notMem fun y hy => ?_
          obtain ⟨s, _, h⟩ := mem_biUnion.1 hy
          rw [dif_neg fun h => hx ⟨s, h⟩] at h
          exact notMem_empty _ h
        obtain ⟨s, hs⟩ := hx
        refine le_trans (card_le_card (t := ((O s).near ⟨x, hs⟩).map
          (Function.Embedding.subtype _)) fun y hy => ?_) ?_
        · obtain ⟨s', _, h⟩ := mem_biUnion.1 hy
          by_cases h' : In s' x
          · obtain rfl := uniq _ _ _ h' hs
            rwa [dif_pos h'] at h
          · rw [dif_neg h'] at h
            exact absurd h (notMem_empty _)
        · rw [card_map]
          exact leN _ ((O s).nearc _)
      near_spec := fun x c h => by
        obtain ⟨hI, hm⟩ := (memU c x).1 h
        obtain ⟨u, hu, hr⟩ := (O c.1).nears _ _ hm
        refine ⟨u.1, mem_biUnion.2 ⟨c.1, mem_univ _, ?_⟩, (memrows c u.1).2 ⟨u.2, hr⟩⟩
        rw [dif_pos hI]
        exact Finset.mem_map.2 ⟨u, hu, rfl⟩
      sum_le := fun w hw x => by
        by_cases hx : x ∈ exits R
        · refine le_trans (le_of_eq (sum_eq_zero fun c hc => ?_)) C20
          exact absurd hx (((memrows c x).1 (mem_filter.1 hc).2).1.2)
        obtain ⟨s, hs⟩ := free_in x hx
        rw [inner s x hs (K w) (fun c => x ∈ rows c) fun c h => h]
        refine le_of_eq_of_le (sum_congr ?_ fun e _ => ?_)
          ((O s).sum_le (mt W Fw hw s) (supp w hw s) ⟨x, hs⟩)
        · ext e
          simp only [mem_filter, mem_univ, true_and, memrows]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hs, h⟩⟩
        · simp only [hK, dif_pos hw]
      step_le := fun w hw x v => by
        have nn : 0 ≤ C₂ * Ps x (w v) := mul_nonneg C20 (Fw.nonneg _ _)
        by_cases hx : x ∈ exits R
        · refine le_trans (le_of_eq (sum_eq_zero fun c hc => ?_)) nn
          exact absurd hx (((memrows c x).1 (mem_filter.1 hc).2.1).1.2)
        obtain ⟨s, hs⟩ := free_in x hx
        by_cases hv : In s v
        swap
        · refine le_trans (le_of_eq (sum_eq_zero fun c hc => ?_)) nn
          obtain ⟨h1, h2⟩ := (mem_filter.1 hc).2
          obtain ⟨hI, _⟩ := (memrows c x).1 h1
          rw [sgin c x hI] at h2
          have : In c.1 v := h2 ▸ (c.2.σ ⟨x, hI⟩).2
          obtain rfl := uniq _ _ _ hI hs
          exact absurd this hv
        rw [inner s x hs (K w) (fun c => x ∈ rows c ∧ sg c x = v) fun c h => h.1]
        refine le_of_eq_of_le (sum_congr ?_ fun e _ => ?_)
          ((O s).step_le (mt W Fw hw s) (supp w hw s) ⟨x, hs⟩ ⟨v, hv⟩)
        · ext e
          simp only [mem_filter, mem_univ, true_and, memrows, sgin ⟨s, e⟩ x hs]
          constructor
          · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, Subtype.ext h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨hs, h1⟩, congrArg Subtype.val h2⟩
        · simp only [hK, dif_pos hw] }
  refine ⟨F, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun w hw => ?_,
    fun d x h => ((memU d x).1 h).1.2, fun w hw S hS => ?_⟩
  · change w ∈ Om R Ps at hw
    change mu w = _
    simp only [hmu, dif_pos hw]
    conv_rhs => rw [← glue_mt W Fw hw]
    rw [law_glue]
  change w ∈ Om R Ps at hw
  -- the exceptional rows, sector by sector
  set Ss : ∀ s : ZMod k, Finset (SRow lev R s) := fun s =>
    S.subtype (fun x => lev x = s ∧ x ∉ exits R) with hSs
  have Sc : ∀ s, ((Ss s).card : ℝ) ≤ (n : ℝ) ^ e := fun s => by
    refine le_trans (Nat.cast_le.2 ?_) hS
    rw [hSs]
    simp only [card_subtype]
    exact card_filter_le _ _
  have av := fun s => (O s).avail (mt W Fw hw s) (supp w hw s) (Ss s) (Sc s)
  choose Ex e1 e2 e3 using av
  set E : Finset ι := univ.biUnion fun s => (Ex s).map (Function.Embedding.subtype _) with hE
  have memE : ∀ s (u : SRow lev R s), u.1 ∈ E ↔ u ∈ Ex s := by
    intro s u
    rw [hE, mem_biUnion]
    constructor
    · rintro ⟨s', _, h⟩
      obtain ⟨v, hv, e⟩ := Finset.mem_map.1 h
      change v.1 = u.1 at e
      have hs : s' = s := uniq _ _ _ (e ▸ v.2) u.2
      subst hs
      rwa [show v = u from Subtype.ext e] at hv
    · intro h
      exact ⟨s, mem_univ _, Finset.mem_map.2 ⟨u, h, rfl⟩⟩
  have Ssum : ∑ s, (Ss s).card ≤ S.card := by
    have h1 : ∀ s, (Ss s).card = (S.filter fun x => In s x).card := fun s => by
      rw [hSs]
      simp only [card_subtype]
      congr 1
    simp only [h1]
    simp only [card_filter]
    rw [sum_comm, card_eq_sum_ones]
    refine sum_le_sum fun x _ => ?_
    rw [← card_filter]
    refine card_le_one.2 fun s hs s' hs' => ?_
    exact uniq _ _ x (mem_filter.1 hs).2 (mem_filter.1 hs').2
  refine ⟨E, ?_, fun x hx hxE v hvE => ?_, fun x hx hxE => ?_⟩
  · have h1 : (E.card : ℝ) ≤ ∑ s, ((Ex s).card : ℝ) := by
      have : E.card ≤ ∑ s, (Ex s).card := by
        refine card_biUnion_le.trans (sum_le_sum fun s _ => ?_)
        rw [card_map]
      exact_mod_cast this
    refine h1.trans ?_
    have h2 : ∀ s, ((Ex s).card : ℝ) ≤ ε * (Ss s).card := fun s => e1 s
    refine (sum_le_sum fun s _ => h2 s).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Ssum) ε0
  · change x ∉ exits R at hx
    change c * Ps x (w v) ≤ ∑ e ∈ univ.filter (fun e => x ∈ rows e ∧ sg e x = v ∧
      ∀ y ∈ rows e, y ∈ S → y = x ∨ y = v), K w e
    obtain ⟨s, hs⟩ := free_in x hx
    have nn : 0 ≤ ∑ e ∈ univ.filter (fun e => x ∈ rows e ∧ sg e x = v ∧
        ∀ y ∈ rows e, y ∈ S → y = x ∨ y = v), K w e := sum_nonneg fun e _ => by
      simp only [hK, dif_pos hw]; exact (O e.1).K0 _ _
    by_cases hz : Ps x (w v) = 0
    · rw [hz, mul_zero]; exact nn
    have hv : In s v := by
      obtain ⟨hl, _, hen⟩ := Fw.supp _ _ hz
      refine ⟨?_, fun h => hen ((exit_entry W hw v).1 h)⟩
      rw [lev_Om W Fw hw, hs.1] at hl
      exact add_right_cancel hl
    have xE : (⟨x, hs⟩ : SRow lev R s) ∉ Ex s := fun h => hxE ((memE s ⟨x, hs⟩).2 h)
    have vE : (⟨v, hv⟩ : SRow lev R s) ∉ Ex s := fun h => hvE ((memE s ⟨v, hv⟩).2 h)
    refine le_trans (e2 s ⟨x, hs⟩ xE ⟨v, hv⟩ vE) ?_
    rw [inner s x hs (K w) (fun e => x ∈ rows e ∧ sg e x = v ∧
      ∀ y ∈ rows e, y ∈ S → y = x ∨ y = v) fun c h => h.1]
    refine le_of_eq (sum_congr ?_ fun e _ => ?_).symm
    swap
    · simp only [hK, dif_pos hw]
    ext e
    simp only [mem_filter, mem_univ, true_and]
    rw [memrows, sgin ⟨s, e⟩ x hs]
    constructor
    · rintro ⟨⟨_, h1⟩, h2, h3⟩
      refine ⟨h1, Subtype.ext h2, fun y hy hyS => ?_⟩
      have := h3 y.1 ((memrows ⟨s, e⟩ y.1).2 ⟨y.2, hy⟩) (mem_subtype.1 hyS)
      exact this.imp (fun h => Subtype.ext h) fun h => Subtype.ext h
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨hs, h1⟩, congrArg Subtype.val h2, fun y hy hyS => ?_⟩
      obtain ⟨hy', hm⟩ := (memrows ⟨s, e⟩ y).1 hy
      have := h3 ⟨y, hy'⟩ hm (mem_subtype.2 hyS)
      exact this.imp (fun h => congrArg Subtype.val h) fun h => congrArg Subtype.val h
  · change x ∉ exits R at hx
    change ∑ v ∈ S ∪ E, Ps x (w v) ≤ 1 / 2
    obtain ⟨s, hs⟩ := free_in x hx
    have xE : (⟨x, hs⟩ : SRow lev R s) ∉ Ex s := fun h => hxE ((memE s ⟨x, hs⟩).2 h)
    refine le_trans (le_of_eq ?_) (e3 s ⟨x, hs⟩ xE)
    change _ = ∑ v ∈ Ss s ∪ Ex s, Ps x (w v.1)
    have h1 : ∑ v ∈ S ∪ E, Ps x (w v) =
        ∑ v ∈ (S ∪ E).filter (fun v => In s v), Ps x (w v) := by
      symm
      refine sum_filter_of_ne fun v _ h => ?_
      obtain ⟨hl, _, hen⟩ := Fw.supp _ _ h
      refine ⟨?_, fun h => hen ((exit_entry W hw v).1 h)⟩
      rw [lev_Om W Fw hw, hs.1] at hl
      exact add_right_cancel hl
    rw [h1]
    refine (sum_bij (fun (v : SRow lev R s) _ => v.1) (fun v hv => ?_)
      (fun a _ b _ e => Subtype.ext e) (fun v hv => ?_) fun _ _ => rfl).symm
    · refine mem_filter.2 ⟨?_, v.2⟩
      rcases mem_union.1 hv with h | h
      · exact mem_union_left _ (mem_subtype.1 h)
      · exact mem_union_right _ ((memE s v).2 h)
    · obtain ⟨h, hv'⟩ := mem_filter.1 hv
      refine ⟨⟨v, hv'⟩, mem_union.2 ?_, rfl⟩
      rcases mem_union.1 h with h | h
      · exact Or.inl (mem_subtype.2 h)
      · exact Or.inr ((memE s ⟨v, hv'⟩).1 h)

end

end Realization.Landmarks
