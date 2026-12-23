module

public import RuskeySavage.Reserve.Scaling
public import RuskeySavage.Reserve.Slack
public import RuskeySavage.Tools.CutCriterion
public import RuskeySavage.Ordering.Main

@[expose] public section

/-!
# The reserve theorem

Together with `StepOptimum`, proved in `Ordering/Main.lean`, this gives `StepRanks`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Reserve

open Finset SimpleGraph RuskeySavage Combined.Ranks

noncomputable section

open Classical

variable {n : ℕ}

/-- The weights `p^i` exist (the scaling lemma applied to the graph of the admitted edges). -/
lemma exists_scaled {M : Finset (Sym2 (V n))} (hM : IsMaximalMatchingOf (Q n) M) :
    ∃ p : Fin n → Sym2 (V n) → ℝ, Scaled M p := by
  have one : ∀ i : Fin n, ∃ (p : Sym2 (V n) → ℝ) (a : ℕ → V n → ℝ), IsWeight (Adm M i) p ∧
      (∀ v, wdeg p v = chi (SS M i v)) ∧ ∀ u v, s(u, v) ∈ Adm M i →
        Filter.Tendsto (fun k => Real.exp (a k u + a k v)) Filter.atTop (nhds (p s(u, v))) := by
    intro i
    set J := ((T M).filter fun t => t.2 = i).image fun t => tr t.2 t.1 with hJ
    set S := univ.filter fun v => SS M i v with hS
    have hJA : J ⊆ Adm M i := by
      intro e he
      obtain ⟨⟨π, j⟩, ht, rfl⟩ := mem_image.1 he
      obtain ⟨ht, hj⟩ := mem_filter.1 ht
      change j = i at hj
      subst j
      have hT := mem_T.1 ht
      refine mem_Adm.2 ⟨img_free hM ht, fun c => ?_, fun v hv => ?_⟩
      · obtain ⟨w, hw⟩ := c
        have hw' : tr i π = s(w, fl i w) := hw
        apply hT.2.1
        have e : π = tr i s(w, fl i w) := by rw [← hw', tr_tr]
        refine ⟨w, e.trans ?_⟩
        change s(fl i w, fl i (fl i w)) = _
        rw [fl_fl]
        exact Sym2.eq_swap
      · exact ⟨π, ht, mem_tr.1 hv⟩
    have hloop : ∀ e ∈ Adm M i, ¬ e.IsDiag := fun e he =>
      (Q n).not_isDiag_of_mem_edgeSet (mem_freeE.1 (mem_Adm.1 he).1).1
    have hSA : ∀ e ∈ Adm M i, ∀ v ∈ e, v ∈ S := fun e he v hv =>
      mem_filter.2 ⟨mem_univ _, (mem_Adm.1 he).2.2 v hv⟩
    have hJ1 : ∀ v ∈ S, deg J v = 1 := by
      intro v hv
      obtain ⟨π, ht, hm⟩ := (mem_filter.1 hv).2
      have : J.filter (fun e => v ∈ e) = {tr i π} := by
        ext e
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨he, hv'⟩
          obtain ⟨⟨π', j⟩, ht', rfl⟩ := mem_image.1 he
          obtain ⟨ht', hj⟩ := mem_filter.1 ht'
          change j = i at hj
          subst j
          rw [edge_unique hM (mem_T.1 ht').1 (mem_T.1 ht).1 (mem_tr.1 hv') hm]
        · rintro rfl
          exact ⟨mem_image.2 ⟨(π, i), mem_filter.2 ⟨ht, rfl⟩, rfl⟩, mem_tr.2 hm⟩
      unfold deg
      rw [this, card_singleton]
    obtain ⟨p, a, h1, h2, h3⟩ := exists_scaling (Adm M i) J S hJA hloop hSA hJ1
    refine ⟨p, a, h1, fun v => ?_, h3⟩
    rw [h2 v]
    by_cases h : SS M i v
    · rw [chi_pos h, if_pos (mem_filter.2 ⟨mem_univ _, h⟩)]
    · rw [chi_neg h, if_neg fun c => h (mem_filter.1 c).2]
  choose p a h1 h2 h3 using one
  exact ⟨p, ⟨h1, h2, fun i => ⟨a i, h3 i⟩⟩⟩

/-- **The reserve theorem**. -/
theorem stepReserve : Combined.StepReserve := by
  intro n hn M ρ hM hρlo ρ1
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have ρ0 : 0 < ρ := lt_of_lt_of_le (Real.rpow_pos_of_pos n0 _) hρlo
  have nρ : 1 ≤ (n : ℝ) * ρ ^ 3 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg n0.le _) hρlo 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le,
      show (-(1 / 3) : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one] at h
    have := mul_le_mul_of_nonneg_left h n0.le
    rwa [mul_inv_cancel₀ n0.ne'] at this
  obtain ⟨p, hp⟩ := exists_scaled hM
  -- a cut with `I = ∅`, to use the facts that do not depend on `I`
  set X0 : Cut n := ⟨M, hM, hn, ∅, fun _ _ _ h => absurd h (notMem_empty _)⟩ with hX0
  have hp0 : Scaled X0.M p := hp
  set l := lw p with hl
  have l0 : ∀ e, 0 ≤ l e := lw_nonneg X0 hp0
  have ldeg : ∀ v, wdeg l v ≤ 1 := wdeg_lw_le_one X0 hp0
  set x := xw p M with hx
  have xW : IsWeight (freeE M) x := xw_weight X0 hp0
  have xdeg : ∀ v, wdeg x v = bdem M v := wdeg_xw X0 hp0
  have lx : ∀ e, l e ≤ x e := fun e => le_add_of_nonneg_left (G0_nonneg hn e)
  obtain ⟨K, stop⟩ := stops (l := l) ldeg ρ0 ρ1
  set a := sq_ l ρ K with ha
  have g := good (l := l) ldeg ρ0 ρ1 K
  have a0 : ∀ v, 0 ≤ a v := fun v => (sq_nonneg ρ).trans (g.low v)
  set l' := lp l ρ a with hl'
  have l'0 : ∀ e, 0 ≤ l' e := fun e => le_min (l0 e) (mul_nonneg ρ0.le (by
    induction e using Sym2.ind with
    | h u v => exact mul_nonneg (a0 u) (a0 v)))
  set t := 1 / 10 ^ 4 * ρ ^ 2 with ht
  have ρq : ρ ^ 2 ≤ 1 / 4 := by nlinarith
  have ρ2 : 0 < ρ ^ 2 := pow_pos ρ0 2
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 := by simp only [ht]; linarith
  have bge : ∀ v, (1 : ℝ) ≤ bdem M v := fun v => by
    have : 1 ≤ bdem M v := by
      have := hM.1.2 v
      unfold bdem; omega
    exact_mod_cast this
  have ble : ∀ v, (bdem M v : ℝ) ≤ 2 := fun v => by
    have : bdem M v ≤ 2 := by unfold bdem; omega
    exact_mod_cast this
  -- the emission, for each parity
  have emission : ∀ β : Bool, ∃ y z : Sym2 (V n) → ℝ, IsWeight (freeE M) y ∧
      (∀ v, wdeg y v = bdem M v) ∧ (∀ e, 0 ≤ z e) ∧ (∀ e, z e ≤ y e) ∧
      (∀ e, z e ≤ 32 * t / n) ∧
      ∀ v, decide (IsEvenV v) = β → a v < 1 → wdeg z v = t := by
    intro β
    set src : V n → Prop := fun v => decide (IsEvenV v) = β with hsrc
    have adj_src : ∀ v w, s(v, w) ∈ freeE M → (src v ↔ ¬ src w) := by
      intro v w h
      have hadj : (Q n).Adj v w := (mem_freeE.1 h).1
      obtain ⟨j, hj⟩ := adj_dir hadj
      simp only [hsrc, hj, parity_fl]
      cases decide (IsEvenV v) <;> cases β <;> simp
    set U : V n → Prop := fun v => a v < 1 with hU
    set d : V n × Bool → ℝ := fun q =>
      if src q.1 then
        (if q.2 then (if U q.1 then t else 0) else bdem M q.1 - (if U q.1 then t else 0))
      else (if q.2 then 0 else bdem M q.1) with hd
    set E : Finset (Sym2 (V n × Bool)) := univ.filter fun e =>
      ∃ v w c, e = s((v, c), (w, false)) ∧ src v ∧ ¬ src w ∧ s(v, w) ∈ freeE M with hE
    set cap : Sym2 (V n × Bool) → ℝ := fun e =>
      if e ∈ E then (if ∃ q ∈ e, q.2 = true then 32 * t / n else 4) else 0 with hcap
    set left : V n × Bool → Prop := fun q => src q.1 with hleft
    have d0 : ∀ q, 0 ≤ d q := by
      intro q
      simp only [hd]
      have h1 := bge q.1
      split_ifs <;> linarith
    have capW : IsWeight E cap := by
      refine ⟨fun e => ?_, fun e he => if_neg he⟩
      simp only [hcap]
      split_ifs
      exacts [div_nonneg (mul_nonneg (by norm_num) t0) n0.le, by norm_num, le_rfl]
    have bip : ∀ u v, s(u, v) ∈ E → (left u ↔ ¬ left v) := by
      intro u v h
      obtain ⟨_, v', w', c, e, h1, h2, _⟩ := mem_filter.1 h
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · exact ⟨fun h => absurd h h2, fun h => absurd h1 h⟩
    -- balance of the two parities
    have bal0 : ∑ v, (if src v then (bdem M v : ℝ) else 0)
        = ∑ v, if src v then 0 else (bdem M v : ℝ) := by
      have h := signed_sum_wdeg xW (σ := sgn) (fun u v h => sgn_adj (mem_freeE.1 h).1)
      simp only [xdeg] at h
      have e : ∀ v, sgn v * (bdem M v : ℝ) = (if β then 1 else -1) *
          ((if src v then (bdem M v : ℝ) else 0) - if src v then 0 else (bdem M v : ℝ)) := by
        intro v
        unfold sgn
        simp only [hsrc]
        by_cases hv : IsEvenV v <;> cases β <;> simp [hv]
      rw [sum_congr rfl fun v _ => e v, ← mul_sum, sum_sub_distrib] at h
      have h' : (if β then (1 : ℝ) else -1) ≠ 0 := by cases β <;> norm_num
      have := (mul_eq_zero.1 h).resolve_left h'
      linarith
    have pairsum : ∀ f : V n × Bool → ℝ, ∑ q, f q = ∑ v, (f (v, false) + f (v, true)) := by
      intro f
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun v _ => by rw [Fintype.sum_bool, add_comm]
    have dl : ∀ v, (if left (v, false) then d (v, false) else 0)
        + (if left (v, true) then d (v, true) else 0) = if src v then (bdem M v : ℝ) else 0 := by
      intro v
      simp only [hleft, hd]
      by_cases h : src v <;> simp [h]
    have dr : ∀ v, (if left (v, false) then 0 else d (v, false))
        + (if left (v, true) then 0 else d (v, true)) = if src v then 0 else (bdem M v : ℝ) := by
      intro v
      simp only [hleft, hd]
      by_cases h : src v <;> simp [h]
    have balance : (∑ q, if left q then d q else 0) = ∑ q, if left q then 0 else d q := by
      rw [pairsum, pairsum, sum_congr rfl fun v _ => dl v, sum_congr rfl fun v _ => dr v]
      exact bal0
    have dtot : ∑ q, d q = 2 * ∑ v, (if src v then 0 else (bdem M v : ℝ)) := by
      have : ∑ q, d q = (∑ q, if left q then d q else 0) + ∑ q, if left q then 0 else d q := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun q _ => by split_ifs <;> ring
      rw [this, balance, pairsum, sum_congr rfl fun v _ => dr v, two_mul]
    -- the cut condition
    have cut : ∀ Kc : Finset (V n × Bool), ∑ q ∈ Kc, d q - (∑ q, d q) / 2 ≤ massIn cap Kc := by
      intro Kc
      set J : Finset (V n) := univ.filter fun w => ¬ src w ∧ (w, false) ∈ Kc with hJ
      set kk : V n → ℕ := fun v => (J.filter fun w => s(v, w) ∈ freeE M).card with hkk
      set capc : Bool → ℝ := fun c => if c then 32 * t / n else 4 with hcapc
      set Ks : Finset (V n × Bool) := Kc.filter fun q => src q.1 with hKs
      -- the mass inside the cut
      have mass : ∑ q ∈ Ks, capc q.2 * kk q.1 ≤ massIn cap Kc := by
        set PP : Finset ((V n × Bool) × V n) :=
          (Ks ×ˢ J).filter fun r => s(r.1.1, r.2) ∈ freeE M with hPP
        set φ : (V n × Bool) × V n → Sym2 (V n × Bool) := fun r => s(r.1, (r.2, false)) with hφ
        have inj : Set.InjOn φ PP := by
          intro r hr r' hr' h
          have h1 := mem_product.1 (mem_filter.1 hr).1
          have h2 := mem_product.1 (mem_filter.1 hr').1
          rcases Sym2.eq_iff.1 h with ⟨e1, e2⟩ | ⟨e1, _⟩
          · exact Prod.ext e1 (Prod.mk.inj e2).1
          · have a1 := (mem_filter.1 h1.1).2
            have a2 := (mem_filter.1 h2.2).2.1
            rw [e1] at a1
            exact absurd a1 a2
        have val : ∀ r ∈ PP, cap (φ r) = capc r.1.2 := by
          intro r hr
          obtain ⟨hr1, hfree⟩ := mem_filter.1 hr
          obtain ⟨hq, hw⟩ := mem_product.1 hr1
          have hs := (mem_filter.1 hq).2
          have hw' := (mem_filter.1 hw).2.1
          have mem : φ r ∈ E :=
            mem_filter.2 ⟨mem_univ _, r.1.1, r.2, r.1.2, rfl, hs, hw', hfree⟩
          have iff : (∃ q ∈ φ r, q.2 = true) ↔ r.1.2 = true := by
            constructor
            · rintro ⟨q, hq, hq2⟩
              rcases Sym2.mem_iff.1 hq with rfl | rfl
              · exact hq2
              · exact absurd hq2 Bool.false_ne_true
            · exact fun h => ⟨r.1, Sym2.mem_mk_left _ _, h⟩
          simp only [hcap, if_pos mem, hcapc]
          exact if_congr iff rfl rfl
        have e1 : ∑ q ∈ Ks, capc q.2 * kk q.1 = ∑ r ∈ PP, capc r.1.2 := by
          conv_rhs => rw [hPP, sum_filter, sum_product]
          refine sum_congr rfl fun q _ => ?_
          rw [← sum_filter]
          change _ = ∑ a ∈ J.filter (fun w => s(q.1, w) ∈ freeE M), capc q.2
          rw [sum_const, nsmul_eq_mul, mul_comm]
        rw [e1, ← sum_congr rfl val, ← sum_image inj]
        unfold massIn
        refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => capW.nonneg e
        obtain ⟨r, hr, rfl⟩ := mem_image.1 he
        obtain ⟨hq, hw⟩ := mem_product.1 (mem_filter.1 hr).1
        refine mem_filter.2 ⟨mem_univ _, fun u hu => ?_⟩
        rcases Sym2.mem_iff.1 hu with rfl | rfl
        exacts [(mem_filter.1 hq).1, (mem_filter.1 hw).2.2]
      -- the demand inside the cut
      have dem : ∑ q ∈ Kc, d q = ∑ q ∈ Ks, d q + ∑ w ∈ J, (bdem M w : ℝ) := by
        rw [← sum_filter_add_sum_filter_not Kc (fun q => src q.1)]
        congr 1
        have e : ∑ q ∈ Kc.filter (fun q => ¬ src q.1), d q
            = ∑ q ∈ J.image (fun w => (w, false)), d q := by
          refine (sum_subset (fun q hq => ?_) (fun q hq hn' => ?_)).symm
          · obtain ⟨w, hw, rfl⟩ := mem_image.1 hq
            have h := (mem_filter.1 hw).2
            exact mem_filter.2 ⟨h.2, h.1⟩
          · obtain ⟨w, c⟩ := q
            obtain ⟨h1, h2⟩ := mem_filter.1 hq
            cases c
            · exact absurd (mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, h2, h1⟩, rfl⟩) hn'
            · simp only [hd, if_neg h2, if_true]
        rw [e, sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
        refine sum_congr rfl fun w hw => ?_
        have h := (mem_filter.1 hw).2.1
        simp [hd, h]
      -- the independent set and the margin
      set I : Finset (V n) := J ∪ univ.filter fun v => src v ∧ kk v = 0 with hI
      have indepI : ∀ u v, s(u, v) ∈ freeE M → u ∈ I → v ∉ I := by
        intro u v h hu hv
        have key : ∀ u v, s(u, v) ∈ freeE M → src u → u ∈ I → v ∈ I → False := by
          intro u v h su hu hv
          have sv : ¬ src v := (adj_src u v h).1 su
          have vJ : v ∈ J := by
            rcases mem_union.1 hv with hv | hv
            · exact hv
            · exact absurd (mem_filter.1 hv).2.1 sv
          rcases mem_union.1 hu with hu | hu
          · exact (mem_filter.1 hu).2.1 su
          · have h0 := (mem_filter.1 hu).2.2
            have : v ∈ J.filter fun w => s(u, w) ∈ freeE M := mem_filter.2 ⟨vJ, h⟩
            rw [card_eq_zero.1 h0] at this
            exact notMem_empty _ this
        by_cases su : src u
        · exact key u v h su hu hv
        · have sv : src v := by
            by_contra c
            exact su ((adj_src u v h).2 c)
          exact key v u (by rwa [Sym2.eq_swap]) sv hv hu
      set X : Cut n := ⟨M, hM, hn, I, indepI⟩ with hX
      have hpX : Scaled X.M p := hp
      set B' : Finset (V n) := univ.filter fun v => src v ∧ U v ∧ 0 < kk v ∧ 32 * kk v < n
        with hB'
      have nb : ∀ v, src v → nbI X v = J.filter fun w => s(v, w) ∈ freeE M := by
        intro v sv
        ext w
        unfold nbI
        rw [mem_filter, mem_filter]
        refine and_congr_left fun h => ?_
        have sw : ¬ src w := (adj_src v w h).1 sv
        change w ∈ I ↔ w ∈ J
        rw [hI, mem_union]
        exact ⟨fun h => h.resolve_right fun c => sw (mem_filter.1 c).2.1, Or.inl⟩
      have marg : t * B'.card ≤ X.lam := by
        refine margin X hpX ρ0 ρ1 K B' (fun v hv => ?_) (fun v hv => (mem_filter.1 hv).2.2.1)
          (fun v hv => ?_)
        · obtain ⟨_, sv, _, hk, _⟩ := mem_filter.1 hv
          intro c
          change v ∈ I at c
          rcases mem_union.1 c with c | c
          · exact (mem_filter.1 c).2.1 sv
          · have := (mem_filter.1 c).2.2
            omega
        · obtain ⟨_, sv, _, _, hk⟩ := mem_filter.1 hv
          rw [nb v sv]
          have : (32 : ℝ) * kk v ≤ n := by exact_mod_cast hk.le
          simp only [hkk] at this
          linarith
      -- the value of `λ(I)`
      have lamI : X.lam = (∑ v, if src v then 0 else (bdem M v : ℝ))
          - (∑ w ∈ J, (bdem M w : ℝ))
          - ∑ v, if src v ∧ kk v = 0 then (bdem M v : ℝ) else 0 := by
        unfold Cut.lam
        have htot : ∑ v, (bdem M v : ℝ) = 2 * ∑ v, if src v then 0 else (bdem M v : ℝ) := by
          have : ∑ v, (bdem M v : ℝ) = (∑ v, if src v then (bdem M v : ℝ) else 0)
              + ∑ v, if src v then 0 else (bdem M v : ℝ) := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun v _ => by split_ifs <;> ring
          rw [this, bal0, two_mul]
        have hIsum : ∑ v ∈ I, (bdem M v : ℝ) = (∑ w ∈ J, (bdem M w : ℝ))
            + ∑ v, if src v ∧ kk v = 0 then (bdem M v : ℝ) else 0 := by
          rw [hI]
          refine (sum_union ?_).trans (by rw [← sum_filter])
          rw [Finset.disjoint_left]
          intro v hv hv'
          exact (mem_filter.1 hv).2.1 (mem_filter.1 hv').2.1
        change (∑ v, (bdem M v : ℝ)) / 2 - ∑ v ∈ I, (bdem M v : ℝ) = _
        rw [htot, hIsum]; ring
      -- the loss at each source
      set loss : V n → ℝ := fun v => if src v ∧ kk v = 0 then (bdem M v : ℝ) else 0 with hloss
      have each : ∀ v, (if src v then
            max 0 (d (v, false) - capc false * kk v) + max 0 (d (v, true) - capc true * kk v)
            else 0) ≤ loss v + (if v ∈ B' then t else 0) := by
        intro v
        have lv : 0 ≤ loss v := by
          simp only [hloss]; split_ifs
          exacts [(zero_le_one.trans (bge v)), le_rfl]
        have tv : 0 ≤ (if v ∈ B' then t else 0) := by split_ifs <;> linarith
        by_cases sv : src v
        swap
        · rw [if_neg sv]; linarith
        rw [if_pos sv]
        have eF : d (v, false) = bdem M v - (if U v then t else 0) := by simp [hd, sv]
        have eT : d (v, true) = if U v then t else 0 := by simp [hd, sv]
        have c1 : capc false = 4 := by simp [hcapc]
        have c2 : capc true = 32 * t / n := by simp [hcapc]
        rw [eF, eT, c1, c2]
        have b1 := bge v
        have b2 := ble v
        have U0 : 0 ≤ (if U v then t else 0) := by split_ifs <;> linarith
        have U1 : (if U v then t else 0) ≤ 1 := by split_ifs <;> linarith
        rcases Nat.eq_zero_or_pos (kk v) with hk | hk
        · have : loss v = bdem M v := by simp only [hloss]; rw [if_pos ⟨sv, hk⟩]
          rw [hk, Nat.cast_zero, mul_zero, mul_zero, sub_zero, sub_zero,
            max_eq_right (by linarith), max_eq_right U0]
          linarith
        · have k1 : (1 : ℝ) ≤ kk v := by exact_mod_cast hk
          have m1 : max 0 ((bdem M v : ℝ) - (if U v then t else 0) - 4 * kk v) = 0 :=
            max_eq_left (by linarith)
          rw [m1, zero_add]
          have q0 : 0 ≤ 32 * t / n * kk v :=
            mul_nonneg (div_nonneg (mul_nonneg (by norm_num) t0) n0.le) (Nat.cast_nonneg _)
          have m2 : max 0 ((if U v then t else 0) - 32 * t / n * kk v)
              ≤ (if v ∈ B' then t else 0) := by
            refine max_le tv ?_
            by_cases hUv : U v
            swap
            · rw [if_neg hUv]; linarith
            rw [if_pos hUv]
            by_cases h32 : 32 * kk v < n
            · rw [if_pos (mem_filter.2 ⟨mem_univ _, sv, hUv, hk, h32⟩)]; linarith
            · have h' : (n : ℝ) ≤ 32 * kk v := by exact_mod_cast not_lt.1 h32
              have : t ≤ 32 * t / n * kk v := by
                rw [div_mul_eq_mul_div, le_div_iff₀ n0]
                have := mul_le_mul_of_nonneg_left h' t0
                linear_combination this
              linarith
          linarith
      have slack : ∑ q ∈ Ks, (d q - capc q.2 * kk q.1)
          ≤ (∑ v, loss v) + t * B'.card := by
        refine (sum_le_sum fun q _ => le_max_right 0 _).trans ?_
        refine (sum_le_sum_of_subset_of_nonneg
          (show Ks ⊆ univ.filter fun q : V n × Bool => src q.1 from fun q hq =>
            mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2⟩)
          fun q _ _ => le_max_left 0 _).trans ?_
        rw [sum_filter, pairsum]
        have : t * B'.card = ∑ v, if v ∈ B' then t else 0 := by
          rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
        rw [this, ← sum_add_distrib]
        refine sum_le_sum fun v _ => le_trans (le_of_eq ?_) (each v)
        by_cases sv : src v <;> simp [sv]
      rw [sum_sub_distrib] at slack
      rw [dem, dtot]
      have : ∑ v, loss v = ∑ v, if src v ∧ kk v = 0 then (bdem M v : ℝ) else 0 := rfl
      linarith
    obtain ⟨W, hW, hWc, hWd⟩ := (Combined.Flow.toolFlow (V n × Bool) inferInstance inferInstance
      E left cap d bip capW d0 (by convert balance)).2 (fun I => by convert cut I)
    -- back to the cube
    set yf : V n → V n → ℝ := fun u v => ∑ c, ∑ c', W s((u, c), (v, c')) with hyf
    set zf : V n → V n → ℝ := fun u v =>
      ∑ c, ∑ c', if c = true ∨ c' = true then W s((u, c), (v, c')) else 0 with hzf
    have ysym : ∀ u v, yf u v = yf v u := fun u v => by
      simp only [hyf]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [Sym2.eq_swap]
    have zsym : ∀ u v, zf u v = zf v u := fun u v => by
      simp only [hzf]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
        rw [Sym2.eq_swap]; exact if_congr Or.comm rfl rfl
    set y : Sym2 (V n) → ℝ := Sym2.lift ⟨yf, ysym⟩ with hy
    set z : Sym2 (V n) → ℝ := Sym2.lift ⟨zf, zsym⟩ with hz
    have Wsupp : ∀ u c v c', W s((u, c), (v, c')) ≠ 0 →
        s(u, v) ∈ freeE M ∧ (src u ∧ ¬ src v ∧ c' = false ∨ src v ∧ ¬ src u ∧ c = false) := by
      intro u c v c' h
      have hm := hW.mem_of_ne h
      obtain ⟨_, a', b', c'', e, h1, h2, h3'⟩ := mem_filter.1 hm
      rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
        exact ⟨h3', Or.inl ⟨h1, h2, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
        exact ⟨by rwa [Sym2.eq_swap], Or.inr ⟨h1, h2, rfl⟩⟩
    have zf0 : ∀ u v, 0 ≤ zf u v := fun u v => by
      refine sum_nonneg fun c _ => sum_nonneg fun c' _ => ?_
      by_cases h : c = true ∨ c' = true
      · rw [if_pos h]; exact hW.nonneg _
      · rw [if_neg h]
    have zfy : ∀ u v, zf u v ≤ yf u v := fun u v => by
      refine sum_le_sum fun c _ => sum_le_sum fun c' _ => ?_
      by_cases h : c = true ∨ c' = true
      · rw [if_pos h]
      · rw [if_neg h]; exact hW.nonneg _
    have z0 : ∀ e, 0 ≤ z e := fun e => by
      induction e using Sym2.ind with
      | h u v => exact zf0 u v
    have zy : ∀ e, z e ≤ y e := fun e => by
      induction e using Sym2.ind with
      | h u v => exact zfy u v
    have yW : IsWeight (freeE M) y := by
      refine ⟨fun e => (z0 e).trans (zy e), fun e he => ?_⟩
      induction e using Sym2.ind with
      | h u v =>
        change yf u v = 0
        refine sum_eq_zero fun c _ => sum_eq_zero fun c' _ => ?_
        by_contra h
        exact he (Wsupp u c v c' h).1
    have wd : ∀ (v : V n) (c : Bool), wdeg W (v, c) = ∑ u, ∑ c', W s((v, c), (u, c')) := by
      intro v c
      unfold wdeg
      rw [Fintype.sum_prod_type]
    have ydeg : ∀ v, wdeg y v = bdem M v := by
      intro v
      have e : wdeg y v = wdeg W (v, false) + wdeg W (v, true) := by
        rw [wd, wd, ← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        change ∑ c, ∑ c', W s((v, c), (u, c')) = _
        rw [Fintype.sum_bool, add_comm]
      rw [e, hWd, hWd]
      simp only [hd]
      by_cases sv : src v <;> simp [sv]
    refine ⟨y, z, yW, ydeg, z0, zy, fun e => ?_, fun v sv hUv => ?_⟩
    · have q0 : 0 ≤ 32 * t / n := div_nonneg (mul_nonneg (by norm_num) t0) n0.le
      induction e using Sym2.ind with
      | h u v =>
        have bound : ∀ u v, src u → zf u v ≤ 32 * t / n := by
          intro u v su
          have only : zf u v = W s((u, true), (v, false)) := by
            have h0 : ∀ c, W s((u, c), (v, true)) = 0 := by
              intro c
              by_contra hw
              rcases (Wsupp u c v true hw).2 with ⟨_, _, e⟩ | ⟨_, h2, _⟩
              exacts [Bool.noConfusion e, h2 su]
            simp [hzf, h0]
          rw [only]
          refine (hWc _).trans ?_
          simp only [hcap]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd ⟨(u, true), Sym2.mem_mk_left _ _, rfl⟩ h2
          · exact q0
        change zf u v ≤ 32 * t / n
        by_cases su : src u
        · exact bound u v su
        by_cases sv : src v
        · rw [zsym]; exact bound v u sv
        refine le_trans (le_of_eq ?_) q0
        refine sum_eq_zero fun c _ => sum_eq_zero fun c' _ => ?_
        split_ifs
        swap
        · rfl
        by_contra hw
        rcases (Wsupp u c v c' hw).2 with ⟨h1, _⟩ | ⟨h1, _⟩
        exacts [su h1, sv h1]
    · have e : wdeg z v = wdeg W (v, true) := by
        rw [wd]
        refine sum_congr rfl fun u _ => ?_
        change zf v u = ∑ c', W s((v, true), (u, c'))
        have h0 : W s((v, false), (u, true)) = 0 := by
          by_contra hw
          rcases (Wsupp v false u true hw).2 with ⟨_, _, e⟩ | ⟨_, h2, _⟩
          exacts [Bool.noConfusion e, h2 sv]
        simp [hzf, h0, add_comm]
      rw [e, hWd]
      simp only [hd]
      rw [if_pos sv]
      simp only [if_true]
      exact if_pos hUv
  choose y z yW ydeg z0 zy zc zd using emission
  -- assembly
  set X : Sym2 (V n) → ℝ := fun e => (x e + y false e + y true e) / 3 with hXX
  set P : Sym2 (V n) → ℝ := fun e => (l' e + z false e + z true e) / 3 with hPP
  have l'l : ∀ e, l' e ≤ l e := fun e => min_le_left _ _
  have PX : ∀ e, P e ≤ X e := fun e => by
    have h1 := (l'l e).trans (lx e)
    have h2 := zy false e
    have h3 := zy true e
    simp only [hPP, hXX]; linarith
  have P0 : ∀ e, 0 ≤ P e := fun e => by
    have := l'0 e
    have := z0 false e
    have := z0 true e
    simp only [hPP]; linarith
  have XW : IsWeight (freeE M) X := by
    refine ⟨fun e => (P0 e).trans (PX e), fun e he => ?_⟩
    simp [hXX, xW.off e he, (yW false).off e he, (yW true).off e he]
  have PW : IsWeight (freeE M) P := by
    refine ⟨P0, fun e he => le_antisymm ?_ (P0 e)⟩
    exact (PX e).trans_eq (XW.off e he)
  have thirds : ∀ (f g h : Sym2 (V n) → ℝ) (v : V n),
      wdeg (fun e => (f e + g e + h e) / 3) v = (wdeg f v + wdeg g v + wdeg h v) / 3 := by
    intro f g h v
    unfold wdeg
    rw [← sum_add_distrib, ← sum_add_distrib, sum_div]
  have Xdeg : ∀ v, wdeg X v = bdem M v := fun v => by
    rw [hXX, thirds, xdeg, ydeg, ydeg]; ring
  set c : ℝ := 1 / 10 ^ 4 / 6 with hc
  have Pa : ∀ v, c * a v ≤ wdeg P v := by
    intro v
    have e : wdeg P v = (wdeg l' v + wdeg (z false) v + wdeg (z true) v) / 3 := by
      rw [hPP, thirds]
    have d1 : 0 ≤ wdeg l' v := sum_nonneg fun _ _ => l'0 _
    have d2 : ∀ β, 0 ≤ wdeg (z β) v := fun β => sum_nonneg fun _ _ => z0 β _
    have av := a0 v
    have d3 := d2 false
    have d4 := d2 true
    rw [e]
    by_cases h : 2 * ρ ^ 2 < a v
    · have s := stop v
      have h1 : a v / 2 ≤ wdeg l' v := by
        rcases le_total (ρ ^ 2) (wdeg l' v) with h2 | h2
        · rw [max_eq_right h2] at s; linarith
        · rw [max_eq_left h2] at s; linarith
      simp only [hc]; linarith
    · rw [not_lt] at h
      have hU : a v < 1 := by linarith
      have hz : wdeg (z (decide (IsEvenV v))) v = t := zd _ v rfl hU
      have h1 : t ≤ wdeg (z false) v + wdeg (z true) v := by
        cases hb : decide (IsEvenV v) <;> rw [hb] at hz <;> linarith
      have h2 : c * a v ≤ t / 3 := by
        simp only [hc, ht]; linarith
      linarith
  refine ⟨P, X, ⟨PW, XW, PX, Xdeg, fun v => ?_, fun u v => ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (g.low v) (show (0 : ℝ) ≤ c by simp only [hc]; norm_num)).trans (Pa v)
  · have c0 : 0 < c := by simp only [hc]; norm_num
    have du := Pa u
    have dv := Pa v
    have duv : c * a u * (c * a v) ≤ wdeg P u * wdeg P v :=
      mul_le_mul du dv (mul_nonneg c0.le (a0 v)) ((mul_nonneg c0.le (a0 u)).trans du)
    have low : c ^ 2 * ρ ^ 4 ≤ wdeg P u * wdeg P v := by
      refine le_trans ?_ duv
      have := mul_le_mul (g.low u) (g.low v) (sq_nonneg ρ) (a0 u)
      have := mul_le_mul_of_nonneg_left this (sq_nonneg c)
      linear_combination this
    have h1 : l' s(u, v) ≤ ρ * (a u * a v) := min_le_right _ _
    have h2 : ∀ β, z β s(u, v) ≤ 32 * t * ρ ^ 3 := by
      intro β
      refine (zc β _).trans ?_
      rw [div_le_iff₀ n0]
      have := mul_le_mul_of_nonneg_left nρ (show 0 ≤ 32 * t by linarith)
      linear_combination this
    have h3 := h2 false
    have h4 := h2 true
    have W0 : 0 ≤ wdeg P u * wdeg P v := le_trans (by positivity) low
    have k1 := mul_le_mul_of_nonneg_left duv ρ0.le
    have k2 := mul_le_mul_of_nonneg_left low ρ0.le
    have e1 : ρ * (a u * a v) ≤ 36 * 10 ^ 8 * (ρ * (wdeg P u * wdeg P v)) := by
      simp only [hc] at k1
      linear_combination (36 * 10 ^ 8 : ℝ) * k1
    have e2 : 32 * t * ρ ^ 3 ≤ 32 * 36 * 10 ^ 4 * (ρ * (wdeg P u * wdeg P v)) := by
      simp only [hc] at k2
      simp only [ht]
      linear_combination (32 * 36 * 10 ^ 4 : ℝ) * k2
    have k0 : 0 ≤ ρ * (wdeg P u * wdeg P v) := mul_nonneg ρ0.le W0
    change (l' s(u, v) + z false s(u, v) + z true s(u, v)) / 3 ≤ _
    rw [mul_assoc (2 * 10 ^ 9 : ℝ)]
    linarith

end

end Combined.Reserve

namespace Combined.Reserve

/-- **`StepRanks`** holds. -/
theorem stepRanks : Combined.StepRanks := Combined.Ranks.stepRanks_of_reserve stepReserve

end Combined.Reserve
