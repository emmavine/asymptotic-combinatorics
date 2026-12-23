module

public import RuskeySavage.Levels.ContractingInRegion

@[expose] public section

/-!
# (F1) to (F3) after contraction

`contract`: the statement used by the levels theorem (a bounded number of contractions, then a bounded set of
forbidden links)
and with two regions (many dispersed contractions). The new weight is the corrected weight, read on the new places
through
`phi`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

variable {n : ℕ}

/-- The new weight. -/
noncomputable def newW (P : Finset (Sym2 (V n))) (K : Finset (Place n × Place n)) (W₁ : Sym2 (Place n) → ℝ)
    (e : Sym2 (Place n)) : ℝ := if ∀ p ∈ e, Active (newP P K) p then W₁ (e.map (phi K)) else 0

lemma newW_mk {P : Finset (Sym2 (V n))} {K : Finset (Place n × Place n)} {W₁ : Sym2 (Place n) → ℝ}
    {p q : Place n} (hp : Active (newP P K) p) (hq : Active (newP P K) q) :
    newW P K W₁ s(p, q) = W₁ s(phi K p, phi K q) := by
  unfold newW
  rw [if_pos fun r hr => by rcases Sym2.mem_iff.1 hr with rfl | rfl <;> assumption, Sym2.map_mk]

lemma newW_ne {P : Finset (Sym2 (V n))} {K : Finset (Place n × Place n)} {W₁ : Sym2 (Place n) → ℝ}
    {p q : Place n} (h : newW P K W₁ s(p, q) ≠ 0) : Active (newP P K) p ∧ Active (newP P K) q := by
  unfold newW at h
  split_ifs at h with h1
  · exact ⟨h1 p (Sym2.mem_mk_left _ _), h1 q (Sym2.mem_mk_right _ _)⟩
  · exact absurd rfl h

/-- Rows lost: each touched position is met by few rows. -/
lemma rows_lost {γ : Type} {R R' : Finset γ} {Θ : Finset (V n)} {m s : ℕ} (f : Fin s → γ → V n)
    (hinj : ∀ c, Function.Injective (f c)) (hsub : ∀ k ∈ R, (∀ c, f c k ∉ Θ) → k ∈ R') (B : Finset (V n))
    (hB : ∀ c, ∀ k ∈ R, f c k ∈ Θ → f c k ∈ B) (hm : B.card ≤ m) : (R.card : ℝ) - s * m ≤ R'.card := by
  have h1 : R ⊆ R' ∪ (univ : Finset (Fin s)).biUnion fun c => R.filter fun k => f c k ∈ Θ := by
    intro k hk
    by_cases h : ∀ c, f c k ∉ Θ
    · exact mem_union_left _ (hsub k hk h)
    · push Not at h
      obtain ⟨c, hc⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨hk, hc⟩⟩)
  have h2 : ((univ : Finset (Fin s)).biUnion fun c => R.filter fun k => f c k ∈ Θ).card ≤ s * m := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ m fun c _ => ?_).trans (by simp))
    refine le_trans ?_ hm
    refine card_le_card_of_injOn (f c) (fun k hk => ?_) (hinj c).injOn
    obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hk)
    exact hB c k h3 h4
  have h3 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left h2 _))
  have h4 : (R.card : ℝ) ≤ R'.card + s * m := by exact_mod_cast h3
  linarith

lemma fl_inj_left (x : V n) : Function.Injective fun k : Fin n => fl k x := line1_injective x

/-- **(F1) to (F3) after contraction and removal.** The exponents do not depend on `m₀`. -/
theorem contract (a B C₅ : ℝ) (ha : 0 < a) (hC₅ : 0 ≤ C₅) : ∃ r : ℕ, 2 ≤ r ∧ ∀ m₀ : ℕ, 1 ≤ m₀ →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (t₁ t₄ : ℝ) (M : Finset (Sym2 (V n)))
      (o : Option (Fin n)) (P : Finset (Sym2 (V n))) (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n))
      (priv : V n → Bool) (A : V n → Finset (V n)) (K : Finset (Place n × Place n))
      (X : Finset (Sym2 (Place n))) (Θ : Finset (V n)), (∀ v, deg M v ≤ 1) → 1 ≤ t₁ →
      (n : ℝ) ^ (-4 : ℝ) * regSize o ≤ t₄ → Wiring a B t₁ t₄ M o P W Prot priv A → Links P K →
      (∀ κ ∈ K, W s(κ.1, κ.2) ≠ 0) → Touched P K X Θ r m₀ → (X.card : ℝ) ≤ (n : ℝ) ^ C₅ →
      ∃ W' : Sym2 (Place n) → ℝ, Wiring (a / 2) (B + 1) (t₁ - 3 * m₀) (t₄ - 2 * Θ.card) M o (newP P K) W'
          (Prot \ Θ) priv (fun x => A x \ Θ) ∧
        ∀ p q, W' s(p, q) ≠ 0 → W s(phi K p, phi K q) ≠ 0 ∧ s(phi K p, phi K q) ∉ X := by
  obtain ⟨H₀, hR⟩ := removed_weight a B C₅ ha hC₅
  refine ⟨max 2 H₀, le_max_left _ _, fun m₀ hm₀ => ?_⟩
  obtain ⟨ε, hε, n₀, hR⟩ := hR m₀ hm₀
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(a / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < a / 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((hε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  refine ⟨max 2 (max n₀ n₁), ?_⟩
  intro n hn t₁ t₄ M o P W Prot priv A K X Θ hM ht₁ ht₄ hW hK hKW hΘ hX
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn3 : n₀ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨hε1, hhalf⟩ := hn₁ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hP := hW.forest
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hball : ∀ x : V n, ∀ s ≤ 2, (Θ.filter fun v => hammingDist x v ≤ s).card ≤ m₀ := fun x s hs =>
    (card_le_card fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, (mem_filter.1 hv).2.trans
      (hs.trans (le_max_left _ _))⟩).trans (hΘ.loc x)
  have hΘ' : Touched P K X Θ H₀ m₀ := ⟨hΘ.ends, hΘ.closed, hΘ.forb, fun x =>
    (card_le_card fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, (mem_filter.1 hv).2.trans
      (le_max_right _ _)⟩).trans (hΘ.loc x), hΘ.deg_forb⟩
  obtain ⟨W₁, w1, w2, w3, w4⟩ := hR n hn3 t₁ t₄ M o P W Prot priv A K X Θ hM ht₁ ht₄ hW hK hKW hΘ' hX
  -- places at untouched positions do not change
  have hused : ∀ p : Place n, p ∈ used K → p.1 ∈ Θ := by
    intro p hp
    obtain ⟨κ, hκ, rfl | rfl⟩ := mem_used.1 hp
    exacts [(hΘ.ends κ hκ).1, (hΘ.ends κ hκ).2]
  have hnu : ∀ y ∉ Θ, ∀ c, (y, c) ∉ used K := fun y hy c h => hy (hused _ h)
  have hdeg : ∀ y ∉ Θ, deg (newP P K) y = deg P y := fun y hy => by
    rw [hK.deg_new hP, if_neg fun ⟨c, hc⟩ => hnu y hy c hc, add_zero]
  have hact : ∀ y ∉ Θ, ∀ c, Active (newP P K) (y, c) ↔ Active P (y, c) := fun y hy c => by
    unfold Active; simp only; rw [hdeg y hy]
  have hmg : ∀ p : Place n, ∀ y, deg P p.1 ≤ 1 → Merged P K p.1 y → p.1 ∈ Θ := by
    rintro p y hp ⟨κ, hκ, ⟨h1, -⟩ | ⟨h1, -⟩⟩
    · exact hΘ.closed _ (hΘ.ends κ hκ).1 _ h1.symm' hp
    · exact hΘ.closed _ (hΘ.ends κ hκ).2 _ h1.symm' hp
  have hold : ∀ p, Active (newP P K) p → deg P p.1 ≤ 1 := fun p hp => by
    have := hp.deg_le_one; rw [hK.deg_new hP] at this; omega
  -- a link to an untouched privileged place survives
  have hkeep : ∀ p, Active (newP P K) p → ∀ y ∉ Θ, W s(phi K p, pv priv y) ≠ 0 →
      newW P K W₁ s(p, pv priv y) ≠ 0 := by
    intro p hp y hy h
    have hyP : Active (newP P K) (pv priv y) := (hact y hy _).2 (hW.link _ _ h).2.1
    rw [newW_mk hp hyP, phi_of_not (show pv priv y ∉ used K from hnu y hy _), w2]
    refine ⟨h, fun h' => ?_, fun h' => hy (hΘ.forb _ h' _ (Sym2.mem_mk_right _ _)), (hK.phi_active hP hp).2,
      hnu y hy _⟩
    exact hy (hmg (pv priv y) _ (hW.link _ _ h).2.1.deg_le_one h'.symm)
  have hkeep2 : ∀ x ∉ Θ, ∀ y ∉ Θ, W s(pv priv x, pv priv y) ≠ 0 →
      newW P K W₁ s(pv priv x, pv priv y) ≠ 0 := by
    intro x hx y hy h
    refine hkeep _ ((hact x hx _).2 (hW.link _ _ h).1) y hy ?_
    rw [phi_of_not (hnu x hx _)]; exact h
  have hrow : ∀ (x : V n) (k : Fin n), hammingDist x (fl k x) ≤ 2 := fun x k => by
    rw [hammingDist_fl]; norm_num
  have hrow2 : ∀ (x : V n) (k i : Fin n), hammingDist x (fl k (fl i x)) ≤ 2 := fun x k i =>
    hammingDist_fl_fl _ _ _
  refine ⟨newW P K W₁, ?_, fun p q h => ?_⟩
  swap
  · obtain ⟨h1, h2⟩ := newW_ne h
    rw [newW_mk h1 h2] at h
    obtain ⟨h3, -, h4, -⟩ := (w2 _ _).1 h
    exact ⟨h3, h4⟩
  refine
    { sub := hW.sub.trans subset_union_left
      le := ?_, forest := (merge_links hP hK.apart).1, nonneg := fun e => ?_, link := fun p q h => ?_
      deg_one := fun p hp => ?_, max_le := fun e => ?_, floor := fun e he => ?_
      prot_active := fun v hv => ?_, prot_piece := fun p q hpq hp => ?_
      prot_pair := fun v hv v' hv' hne hr h => ?_, A_sub := fun x y hy => ?_, A_card := fun x => ?_
      A_link := fun p hp y hy => ?_, list2 := fun i x hg => ?_, list3 := fun x i i' hii hi hi' => ?_
      list4 := fun j i hi => ?_ }
  · refine union_subset hW.le fun e he => mem_union_right _ ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    obtain ⟨κ, hκ, rfl⟩ := mem_image.1 hp
    exact freeHor_free (hW.link _ _ (hKW κ hκ)).2.2.1
  · unfold newW; split_ifs <;> [exact w1 _; exact le_rfl]
  · obtain ⟨h1, h2⟩ := newW_ne h
    rw [newW_mk h1 h2] at h
    obtain ⟨h3, h4, -⟩ := (w2 _ _).1 h
    have h5 := hW.link _ _ h3
    rw [phi_fst, phi_fst] at h4 h5
    refine ⟨h1, h2, h5.2.2.1, fun hs => ?_⟩
    rcases (hK.reach_new hP p.1 q.1).1 hs.2.2.2 with h6 | h6
    · refine h5.2.2.2 ⟨h5.1, h5.2.1, fun h7 => hs.2.2.1 (hK.phi_inj hP h1 h2 h7), ?_⟩
      rw [phi_fst, phi_fst]; exact h6
    · exact h4 h6
  · obtain ⟨h1, h2⟩ := hK.phi_active hP hp
    rw [← w3 _ h1 h2]
    unfold wdeg
    have e1 : ∑ q, newW P K W₁ s(p, q) = ∑ q ∈ univ.filter (fun q => Active (newP P K) q),
        W₁ s(phi K p, phi K q) := by
      rw [sum_filter]
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : Active (newP P K) q
      · rw [if_pos hq, newW_mk hp hq]
      · rw [if_neg hq]; by_contra h0; exact hq (newW_ne h0).2
    rw [e1, ← sum_image (f := fun q => W₁ s(phi K p, q)) (g := phi K) fun q hq q' hq' h =>
      hK.phi_inj hP (mem_filter.1 (mem_coe.1 hq)).2 (mem_filter.1 (mem_coe.1 hq')).2 h]
    refine sum_subset (subset_univ _) fun q _ hq => ?_
    by_contra h0
    obtain ⟨h3, -, -, -, h4⟩ := (w2 _ _).1 h0
    obtain ⟨q', hq', rfl⟩ := hK.phi_surj hP (hW.link _ _ h3).2.1 h4
    exact hq (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hq'⟩))
  · -- maximum
    have hp0 : 0 ≤ (n : ℝ) ^ (-(a / 2)) := Real.rpow_nonneg hn0.le _
    unfold newW
    split_ifs with h
    · set e' := e.map (phi K)
      by_cases h0 : W₁ e' = 0
      · rw [h0]; exact hp0
      · have h1 := (abs_le.1 (w4 e' h0)).2
        have h2 := hW.max_le e'
        have h3 := hW.nonneg e'
        have h4 : (n : ℝ) ^ (-a) = (n : ℝ) ^ (-(a / 2)) * (n : ℝ) ^ (-(a / 2)) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
        have h5 : ε n * W e' ≤ 1 / 2 * W e' := mul_le_mul_of_nonneg_right hε1 h3
        nlinarith
    · exact hp0
  · -- floor
    unfold newW at he ⊢
    split_ifs at he ⊢ with h
    · set e' := e.map (phi K)
      have h1 := (abs_le.1 (w4 e' he)).1
      have h0 : W e' ≠ 0 := by
        have : ∀ e, W₁ e ≠ 0 → W e ≠ 0 := fun e => by
          induction e using Sym2.ind with | h p q => exact fun h => ((w2 p q).1 h).1
        exact this _ he
      have h2 := hW.floor e' h0
      have h3 := hW.nonneg e'
      have h5 : ε n * W e' ≤ 1 / 2 * W e' := mul_le_mul_of_nonneg_right hε1 h3
      have h4 : (n : ℝ) ^ (-(B + 1)) = (n : ℝ) ^ (-B) * (n : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
      have h6 : (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hn0 (by norm_num)]; linarith
      have h7 : 0 ≤ (n : ℝ) ^ (-B) := Real.rpow_nonneg hn0.le _
      rw [h4]
      nlinarith
    · exact absurd rfl he
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    exact (hact v h2 _).2 (hW.prot_active v h1)
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hp
    obtain ⟨a1, a2, a3, a4⟩ := hpq
    have h3 : Reach P p.1 q.1 := by
      rcases (hK.reach_new hP p.1 q.1).1 a4 with h6 | h6
      · exact h6
      · exact absurd (hmg p _ (hold p a1) h6) h2
    have h4 : q.1 ∉ Θ := fun h => h2 (hΘ.closed _ h _ h3.symm' (hold p a1))
    exact mem_sdiff.2 ⟨hW.prot_piece p q ⟨(hact _ h2 _).1 a1, (hact _ h4 _).1 a2, a3, h3⟩ h1, h4⟩
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hv'
    refine hW.prot_pair v h1 v' h3 hne hr ?_
    rcases (hK.reach_new hP v v').1 h with h6 | h6
    · exact h6
    · exact absurd (hmg (pv priv v) _ (hW.prot_active v h1).deg_le_one h6) h2
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
    obtain ⟨h3, h4⟩ := hW.A_sub x y h1
    exact ⟨mem_sdiff.2 ⟨h3, h2⟩, h4⟩
  · -- list 1
    have h1 := rows_lost (s := 1) (R := A x) (R' := A x \ Θ) (Θ := Θ) (m := m₀) (fun _ y => y)
      (fun _ => Function.injective_id) (fun y hy h => mem_sdiff.2 ⟨hy, h 0⟩)
      (Θ.filter fun v => hammingDist x v ≤ 2) (fun _ y hy h => by
        obtain ⟨-, i, rfl, -⟩ := hW.A_sub x y hy
        exact mem_filter.2 ⟨h, hrow x i⟩) (hball x 2 le_rfl)
    have h2 := hW.A_card x
    have h3 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    push_cast at h1
    linarith
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
    refine hkeep p hp y h2 (hW.A_link (phi K p) (hK.phi_active hP hp).1 y ?_)
    rw [phi_fst]; exact h1
  · -- list 2
    refine le_trans ?_ (rows_lost (s := 2) (Θ := Θ) (m := m₀)
      (R := (list2 M o i x).filter fun j => fl j x ∈ A x ∧ fl i (fl j x) ∈ A (fl i x) ∧
        W s((fl j x, priv (fl j x)), (fl i (fl j x), priv (fl i (fl j x)))) ≠ 0)
      ![fun k => fl k x, fun k => fl k (fl i x)]
      (fun c => by fin_cases c <;> exact fl_inj_left _) (fun k hk h => ?_)
      (Θ.filter fun v => hammingDist x v ≤ 2) (fun c k _ h => mem_filter.2 ⟨h, ?_⟩) (hball x 2 le_rfl))
    · have h2 := hW.list2 i x hg
      have h3 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
      push_cast
      linarith
    · obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hk
      have t1 : fl k x ∉ Θ := h 0
      have t2 : fl i (fl k x) ∉ Θ := by rw [fl_comm]; exact h 1
      exact mem_filter.2 ⟨h1, mem_sdiff.2 ⟨h2, t1⟩, mem_sdiff.2 ⟨h3, t2⟩, hkeep2 _ t1 _ t2 h4⟩
    · fin_cases c
      · exact hrow x k
      · exact hrow2 x k i
  · -- list 3
    have hi1 := (mem_sdiff.1 hi)
    have hi2 := (mem_sdiff.1 hi')
    refine le_trans ?_ (rows_lost (s := 3) (Θ := Θ) (m := m₀)
      (R := (list3 M o i i' x).filter fun j => (fl j (fl i x) ∈ Prot ∧ fl j x ∈ Prot ∧ fl j (fl i' x) ∈ Prot) ∧
        W s((fl i x, priv (fl i x)), (fl j (fl i x), priv (fl j (fl i x)))) ≠ 0 ∧
        W s((fl j (fl i x), priv (fl j (fl i x))), (fl j x, priv (fl j x))) ≠ 0 ∧
        W s((fl j x, priv (fl j x)), (fl j (fl i' x), priv (fl j (fl i' x)))) ≠ 0 ∧
        W s((fl j (fl i' x), priv (fl j (fl i' x))), (fl i' x, priv (fl i' x))) ≠ 0)
      ![fun k => fl k (fl i x), fun k => fl k x, fun k => fl k (fl i' x)]
      (fun c => by fin_cases c <;> exact fl_inj_left _) (fun k hk h => ?_)
      (Θ.filter fun v => hammingDist x v ≤ 2) (fun c k _ h => mem_filter.2 ⟨h, ?_⟩) (hball x 2 le_rfl))
    · have h2 := hW.list3 x i i' hii hi1.1 hi2.1
      push_cast
      linarith
    · obtain ⟨h1, ⟨p1, p2, p3⟩, e1, e2, e3, e4⟩ := mem_filter.1 hk
      have t1 : fl k (fl i x) ∉ Θ := h 0
      have t2 : fl k x ∉ Θ := h 1
      have t3 : fl k (fl i' x) ∉ Θ := h 2
      exact mem_filter.2 ⟨h1, ⟨mem_sdiff.2 ⟨p1, t1⟩, mem_sdiff.2 ⟨p2, t2⟩, mem_sdiff.2 ⟨p3, t3⟩⟩,
        hkeep2 _ hi1.2 _ t1 e1, hkeep2 _ t1 _ t2 e2, hkeep2 _ t2 _ t3 e3, hkeep2 _ t3 _ hi2.2 e4⟩
    · fin_cases c
      · exact hrow2 x k i
      · exact hrow x k
      · exact hrow2 x k i'
  · -- lists 4
    refine le_trans ?_ (rows_lost (s := 2) (Θ := Θ) (m := Θ.card)
      (R := (list4 M o j i).filter fun x => x ∈ Prot ∧ fl i x ∈ Prot ∧
        W s((x, priv x), (fl i x, priv (fl i x))) ≠ 0) ![fun x => x, fun x => fl i x]
      (fun c => by
        fin_cases c
        · exact Function.injective_id
        · exact fl_injective i) (fun x hx h => ?_) Θ (fun c k _ h => h) le_rfl)
    · have h2 := hW.list4 j i hi
      push_cast
      linarith
    · obtain ⟨h1, p1, p2, h4⟩ := mem_filter.1 hx
      have t1 : x ∉ Θ := h 0
      have t2 : fl i x ∉ Θ := h 1
      exact mem_filter.2 ⟨h1, mem_sdiff.2 ⟨p1, t1⟩, mem_sdiff.2 ⟨p2, t2⟩, hkeep2 _ t1 _ t2 h4⟩

/-- The pieces far from the touched positions are kept. -/
lemma samePiece_new {P : Finset (Sym2 (V n))} {K : Finset (Place n × Place n)}
    {X : Finset (Sym2 (Place n))} {Θ : Finset (V n)} {r m₀ : ℕ} (hP : IsLinearForest P) (hK : Links P K)
    (hΘ : Touched P K X Θ r m₀) {p q : Place n} (h : SamePiece P p q) (hp : p.1 ∉ Θ) :
    SamePiece (newP P K) p q := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hq : q.1 ∉ Θ := fun h => hp (hΘ.closed _ h _ h4.symm' h1.deg_le_one)
  have hdeg : ∀ y ∉ Θ, deg (newP P K) y = deg P y := fun y hy => by
    rw [hK.deg_new hP, if_neg, add_zero]
    rintro ⟨c, hc⟩
    obtain ⟨κ, hκ, h | h⟩ := mem_used.1 hc
    · exact hy (by rw [show y = κ.1.1 by rw [← h]]; exact (hΘ.ends κ hκ).1)
    · exact hy (by rw [show y = κ.2.1 by rw [← h]]; exact (hΘ.ends κ hκ).2)
  refine ⟨?_, ?_, h3, reach_mono subset_union_left h4⟩
  · unfold Active at h1 ⊢; rwa [hdeg _ hp]
  · unfold Active at h2 ⊢; rwa [hdeg _ hq]

end Combined.Lev
