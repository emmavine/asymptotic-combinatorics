module

public import Resolutions.Install.Numbers

/-!
# Installation of the corrections

`StepInstall` (statement in `Steps.lean`): section 6 of the article.
-/

@[expose] public section

namespace Resolutions.Inst

open Finset Filter
open scoped Classical

variable {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
variable {V : Finset W} {E : Finset (Finset W)} {U : ι → Finset W} {K : ℕ} {d : Draw W ι}

/-- A point lies on at most `(n - 1) / 2` blocks. -/
theorem two_deg (G : Geo E) (v : W) : 2 * deg E v + 1 ≤ Fintype.card W := by
  have dis : ∀ e ∈ E.filter (fun e => v ∈ e), ∀ e' ∈ E.filter (fun e => v ∈ e), e ≠ e' → Disjoint (e.erase v) (e'.erase v) := by
    intro e he e' he' ne
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    obtain ⟨h3, h4⟩ := mem_filter.1 he'
    refine disjoint_left.2 fun x hx hx' => ne ?_
    obtain ⟨n1, x1⟩ := mem_erase.1 hx
    exact G.lin e h1 e' h3 x v n1 x1 h2 (mem_erase.1 hx').2 h4
  have h1 : ((E.filter fun e => v ∈ e).biUnion fun e => e.erase v).card = 2 * deg E v := by
    rw [card_biUnion dis]
    have : ∀ e ∈ E.filter (fun e => v ∈ e), (e.erase v).card = 2 := fun e he => by
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      rw [card_erase_of_mem h2, G.three e h1]
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]; rfl
  have h2 : ((E.filter fun e => v ∈ e).biUnion fun e => e.erase v) ⊆ univ.erase v := by
    intro x hx
    obtain ⟨e, _, hx⟩ := mem_biUnion.1 hx
    exact mem_erase.2 ⟨(mem_erase.1 hx).1, mem_univ _⟩
  have h3 := card_le_card h2
  rw [h1, card_erase_of_mem (mem_univ v), card_univ] at h3
  have : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨v⟩
  omega

/-- Counting the pairs (point, block). -/
theorem sum_deg (G : Geo E) {Q : Finset (Finset W)} (hQ : Q ⊆ E) : ∑ v, deg Q v = 3 * Q.card := by
  have : ∀ v, deg Q v = ∑ e ∈ Q, if v ∈ e then 1 else 0 := fun v => deg_eq Q v
  rw [sum_congr rfl fun v _ => this v, sum_comm]
  have h : ∀ e ∈ Q, ∑ v, (if v ∈ e then 1 else 0) = 3 := fun e he => by
    rw [sum_ite_mem, univ_inter, ← card_eq_sum_ones, G.three e (hQ he)]
  rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]

theorem sg_T {p : ι × W} (h : p.2 ∈ d.T p.1) : d.sg p = 1 := by unfold Draw.sg; rw [if_pos h]

theorem sg_R (D : ∀ i, Disjoint (d.R i) (d.T i)) {p : ι × W} (h : p.2 ∈ d.R p.1) : d.sg p = -1 := by
  unfold Draw.sg; rw [if_neg (disjoint_left.1 (D p.1) h), if_pos h]

theorem sg_ne {p : ι × W} (h : d.sg p ≠ 0) : p.2 ∈ d.R p.1 ∪ d.T p.1 := by
  unfold Draw.sg at h
  split_ifs at h with h1 h2
  · exact mem_union_right _ h1
  · exact mem_union_left _ h2
  · exact absurd rfl h

theorem sg_val (p : ι × W) : d.sg p = -1 ∨ d.sg p = 0 ∨ d.sg p = 1 := by
  unfold Draw.sg; split_ifs <;> simp

/-- The places of the gaps. -/
def gapPlaces (U : ι → Finset W) : Finset (ι × W) := univ.filter fun p => p.2 ∈ U p.1

theorem ctx_of (SE : Setting K V E U) (V' : d.Valid V E U) {k C m : ℝ} {mv : Finset (Move W ι)} {l₀ : Finset (Op W ι)}
    (R : Corrections V E d.E₀ d.sg (gapPlaces U) k C m mv l₀) : Ctx E U d mv (l₀.filter fun o => o.2.Nonempty) := by
  have ll : ∀ o ∈ l₀.filter (fun o => o.2.Nonempty), o ∈ l₀ := fun o ho => (mem_filter.1 ho).1
  have out : ∀ p : ι × W, p ∉ gapPlaces U → p.2 ∉ U p.1 := fun p h q => h (mem_filter.2 ⟨mem_univ _, q⟩)
  exact
    { geo := geo_of fun t ht => (SE.sys.triple t ht).2
      row := fun o ho => (R.ops.ok o (ll o ho)).ne
      ne := fun o ho => (mem_filter.1 ho).2
      diff := fun o ho => (R.ops.ok o (ll o ho)).diff
      diff' := fun o ho => (R.ops.ok o (ll o ho)).diff'
      pos := fun o ho p hp => by
        have h := (R.ops.sign o (ll o ho) p).1 hp
        exact ⟨out p h.2, fun q => h.1 (sg_R V'.disj q)⟩
      uniq := fun p j o ho o' ho' h1 h2 h3 h4 =>
        card_le_one.1 (R.ops.partner p j) o (mem_filter.2 ⟨ll o ho, h1, h2⟩) o' (mem_filter.2 ⟨ll o' ho', h3, h4⟩)
      T_out := fun i => disjoint_left.2 fun v hv hu => (mem_sdiff.1 (V'.T_sub i hv)).2 hu
      disj := V'.disj
      m_row := R.moves.ne
      m_block := R.moves.block
      m_inj := R.moves.inj
      m_out := fun x hx p hp => by
        have h := R.moves.out x hx p (.inl hp)
        refine ⟨out p h.2, fun q => ?_, fun q => ?_⟩
        · have := sg_R V'.disj q; rw [h.1] at this; norm_num at this
        · have := sg_T q; rw [h.1] at this; norm_num at this
      m_one := fun x hx y hy p h1 h2 => R.moves.one x hx y hy p (.inl h1) (.inl h2)
      apart := fun x hx o ho p hp => (R.apart x hx o (ll o ho) p).1 hp }

theorem cgen_of {k C m : ℝ} {mv : Finset (Move W ι)} {l₀ : Finset (Op W ι)} {sg : ι × W → ℤ} {Φ : Finset (ι × W)}
    {Ψ : Finset (Finset W)} (R : Corrections V E Ψ sg Φ k C m mv l₀) {D : ι × W → ℤ} (hD : Defect sg D) : CGen mv l₀ D := by
  obtain ⟨Q, hQ, S, hS, cl, h⟩ := R.gen D hD
  exact ⟨Q, hQ, S, hS, fun p => (Nat.le_add_left _ _).trans (cl p).1, h⟩

/-- The sizes. -/
theorem size_of {a k C Q : ℝ} {c₀ : ℕ} (SE : Setting K V E U) (V' : d.Valid V E U) {mv : Finset (Move W ι)}
    {l₀ : Finset (Op W ι)} (R : Corrections V E d.E₀ d.sg (gapPlaces U) k C (Groups.qq a (Fintype.card W) * Fintype.card W) mv l₀)
    (hC : C ≤ c₀) (hcard : Fintype.card ι ≤ Fintype.card W) (hQ : Q = 2 * (Groups.qq a (Fintype.card W) * Fintype.card W))
    (hKQ : (K : ℝ) ≤ Groups.qq a (Fintype.card W) * Fintype.card W)
    (szr : ∀ i, ((d.R i ∪ d.T i).card : ℝ) ≤ Groups.qq a (Fintype.card W) * Fintype.card W)
    (szc : ∀ v, ((univ.filter fun i => v ∈ d.R i ∪ d.T i).card : ℝ) ≤ Groups.qq a (Fintype.card W) * Fintype.card W)
    (hE₀ : ∀ v, (deg d.E₀ v : ℝ) ≤ Groups.qq a (Fintype.card W) * Fintype.card W) :
    Size E U d mv (l₀.filter fun o => o.2.Nonempty) K ⌊Q⌋₊ ⌊2 * Q⌋₊ ⌊4 * Q⌋₊ c₀ := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Groups.qq a (Fintype.card W) * Fintype.card W := ⟨_, rfl⟩
  rw [← hm] at R hQ hKQ szr szc hE₀
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set l := l₀.filter fun o => o.2.Nonempty with hl
  have ll : ∀ o ∈ l, o ∈ l₀ := fun o ho => (mem_filter.1 ho).1
  have W1 : ∀ i, ((WW d mv l i).card : ℝ) ≤ 3 * m := by
    intro i
    have sub : WW d mv l i ⊆ (d.R i ∪ d.T i) ∪ (univ.filter fun v => ∃ o ∈ l₀, o.Pos (i, v) ∨ o.Neg (i, v)) ∪
        univ.filter fun v => ∃ x ∈ mv, x.Pos (i, v) ∨ x.Neg (i, v) := by
      intro v hv
      rcases mem_WW.1 hv with h | h | ⟨o, ho, h⟩ | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, o, ll o ho, h⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    have h1 := Nat.cast_le (α := ℝ).2 ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
    rw [Nat.cast_add, Nat.cast_add] at h1
    have h2 := szr i
    have h3 := R.ops.row i
    have h4 := R.moves.row i
    linarith
  have W2 : ∀ v, ((univ.filter fun i => v ∈ WW d mv l i).card : ℝ) ≤ 3 * m := by
    intro v
    have sub : (univ.filter fun i => v ∈ WW d mv l i) ⊆ (univ.filter fun i => v ∈ d.R i ∪ d.T i) ∪
        (univ.filter fun i => ∃ o ∈ l₀, o.Pos (i, v) ∨ o.Neg (i, v)) ∪
        univ.filter fun i => ∃ x ∈ mv, x.Pos (i, v) ∨ x.Neg (i, v) := by
      intro i hi
      rcases mem_WW.1 (mem_filter.1 hi).2 with h | h | ⟨o, ho, h⟩ | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, mem_union_right _ h⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, mem_union_left _ h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, o, ll o ho, h⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    have h1 := Nat.cast_le (α := ℝ).2 ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
    rw [Nat.cast_add, Nat.cast_add] at h1
    have h2 := szc v
    have h3 := R.ops.col v
    have h4 := R.moves.col v
    linarith
  have m0 : 0 ≤ m := K0.trans hKQ
  refine
    { card := hcard
      many := fun k hk => ?_
      res := fun v => Nat.le_floor ?_
      row := fun i => Nat.le_floor (by have := W1 i; linarith)
      col := fun v => Nat.le_floor (by have := W2 v; linarith)
      bad := fun i => Nat.le_floor ?_
      mult := fun p => ?_ }
  · refine SE.sys.degree _ ?_
    rcases mem_keys.1 hk with h | ⟨_, o, ho, q, hq, e | e⟩
    · exact (mem_sdiff.1 (V'.T_sub _ h)).1
    · rw [e]; exact ((R.ops.ok o (ll o ho)).mem q hq).1
    · rw [e]; exact ((R.ops.ok o (ll o ho)).mem q hq).2
  · have h1 : deg (Rs d mv) v ≤ deg d.E₀ v + (mv.filter fun x => v ∈ x.2).card := by
      unfold Rs deg
      rw [filter_union, filter_image]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have h2 : (mv.filter fun x => v ∈ x.2).card ≤ (univ.filter fun i => ∃ x ∈ mv, x.Pos (i, v) ∨ x.Neg (i, v)).card := by
      refine card_le_card_of_injOn (fun x => x.1.1) (fun x hx => ?_) fun x hx y hy e => ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_univ _, x, h1, .inl ⟨rfl, h2⟩⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hx
        obtain ⟨h3, h4⟩ := mem_filter.1 hy
        exact R.moves.one x h1 y h3 (x.1.1, v) (.inl ⟨rfl, h2⟩) (.inl ⟨e, h4⟩)
    have h3 := Nat.cast_le (α := ℝ).2 (h1.trans (Nat.add_le_add_left h2 _))
    rw [Nat.cast_add] at h3
    have h4 := hE₀ v
    have h5 := R.moves.col v
    linarith
  · have h1 := Nat.cast_le (α := ℝ).2 ((card_union_le (U i ∪ d.R i) (WW d mv l i)).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [Nat.cast_add, Nat.cast_add] at h1
    have h2 : ((U i).card : ℝ) ≤ K := by exact_mod_cast SE.gaps.size i
    have h3 : ((d.R i).card : ℝ) ≤ m := (Nat.cast_le.2 (card_le_card subset_union_left)).trans (szr i)
    have h4 := W1 i
    change ((U i ∪ d.R i ∪ WW d mv l i).card : ℝ) ≤ _
    linarith
  · have h1 : (((l.filter fun o => o.Pos p ∨ o.Neg p).card : ℕ) : ℝ) ≤ c₀ := by
      refine le_trans (Nat.cast_le.2 (card_le_card fun o ho => ?_)) ((R.ops.mult p).trans hC)
      exact mem_filter.2 ⟨ll o (mem_filter.1 ho).1, (mem_filter.1 ho).2⟩
    exact_mod_cast h1

theorem stepInstall : StepInstall := by
  intro HL a ha
  obtain ⟨Ck, HL⟩ := HL a ha
  refine ⟨Ck, fun Cp₀ K => ?_⟩
  obtain ⟨CL, nL, HL⟩ := HL K
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, c₀ = ⌈max CL (2 * Ck)⌉₊ := ⟨_, rfl⟩
  have CLc : CL ≤ c₀ := by rw [hc₀]; exact (le_max_left _ _).trans (Nat.le_ceil _)
  have Ckc : 2 * Ck ≤ c₀ := by rw [hc₀]; exact (le_max_right _ _).trans (Nat.le_ceil _)
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = max Cp₀ 1 := ⟨_, rfl⟩
  have Cp1 : 1 ≤ Cp := by rw [hCp]; exact le_max_right _ _
  have a1 : a ≤ 1 / 10 := ha.2.trans (by norm_num)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ev_big ha.1 a1 Cp1 K c₀)
  refine ⟨100 + 200 * (c₀ : ℝ), max n₀ nL, ?_⟩
  intro W _ _ _ V E hn HP ι _ _ U d SE V' Sz
  have B := hn₀ _ ((le_max_left _ _).trans hn)
  have B1 := B.old
  have HP := hasExchanges_mono HP (show Cp₀ ≤ Cp by rw [hCp]; exact le_max_left _ _)
  have G : Geo E := geo_of fun t ht => (SE.sys.triple t ht).2
  obtain ⟨n, hn'⟩ : ∃ n : ℕ, n = Fintype.card W := ⟨_, rfl⟩
  have np : (0 : ℝ) < Fintype.card W := by exact_mod_cast B1.pos
  -- the numbers
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (Fintype.card W : ℝ) ^ (-(a / 13)) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have qq' : Groups.qq a (Fintype.card W) = q := by unfold Groups.qq; rw [hq]
  have tt4 : Groups.pp a (Fintype.card W) = (Fintype.card W : ℝ) ^ (-(4 * a)) := by
    unfold Groups.pp Groups.tt; rw [← Real.rpow_natCast, ← Real.rpow_mul np.le]; congr 1; push_cast; ring
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have KQ : 3 * (K : ℝ) + 2 ≤ q * Fintype.card W := by rw [hq]; exact B1.kq
  have c0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  have q16 : 38 * q ≤ 1 / 16 := by
    refine le_trans ?_ B.small
    rw [← hq]
    refine mul_le_mul_of_nonneg_right ?_ q0.le
    have : 0 ≤ (1 + (c₀ : ℝ)) * (12 + 4 * c₀) := by positivity
    linarith
  have tQ : 6 * Groups.tt a (Fintype.card W) * Fintype.card W ≤ q * Fintype.card W := by
    rw [hq]; exact mul_le_mul_of_nonneg_right B1.tq np.le
  have szr : ∀ i, ((d.R i ∪ d.T i).card : ℝ) ≤ 6 * Groups.tt a (Fintype.card W) * Fintype.card W := Sz.le_class
  have szc : ∀ v, ((univ.filter fun i => v ∈ d.R i ∪ d.T i).card : ℝ) ≤ 6 * Groups.tt a (Fintype.card W) * Fintype.card W :=
    Sz.le_point
  have tl : 6 * Groups.tt a (Fintype.card W) * Fintype.card W ≤ (Fintype.card W : ℝ) ^ (1 - 99 / 100 * a) := by
    refine le_trans (le_of_eq ?_) B1.tl; unfold Groups.tt; ring
  -- the number of indices
  have hcard : Fintype.card ι ≤ Fintype.card W := by
    have hV : V.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      have h := SE.sys.points
      rw [compl_empty, card_univ] at h
      have h' : (Fintype.card W : ℝ) ≤ K := by exact_mod_cast h
      have : q * Fintype.card W ≤ 1 * Fintype.card W := mul_le_mul_of_nonneg_right (by linarith) np.le
      linarith
    obtain ⟨v, hv⟩ := hV
    have h1 := SE.gaps.name v hv
    have h2 := SE.gaps.name_le v hv
    have h3 := two_deg G v
    have h4 : 2 * K ≤ Fintype.card W := by
      have : q * Fintype.card W ≤ 1 * Fintype.card W := mul_le_mul_of_nonneg_right (by linarith) np.le
      have : 2 * (K : ℝ) ≤ Fintype.card W := by linarith
      exact_mod_cast this
    omega
  -- the reserved blocks
  have hE₀ : ∀ v, (deg d.E₀ v : ℝ) ≤ q * Fintype.card W := by
    intro v
    by_cases hv : v ∈ V
    · have h1 := (abs_le.1 (Sz.blocks v hv)).2
      have h2 := B1.pq
      rw [← hq, ← tt4] at h2
      have h3 : Groups.pp a (Fintype.card W) * Fintype.card ι ≤ Groups.pp a (Fintype.card W) * Fintype.card W := by
        refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 hcard) ?_
        rw [tt4]; positivity
      linarith
    · have : deg d.E₀ v = 0 := by
        by_contra z
        obtain ⟨e, he, h⟩ := deg_ne.1 z
        exact hv ((SE.sys.triple e (V'.blocks he)).1 h)
      rw [this, Nat.cast_zero]; positivity
  have hΨ : (d.E₀.card : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 / 100 := by
    have h1 : ((∑ v, deg d.E₀ v : ℕ) : ℝ) ≤ Fintype.card W * (q * Fintype.card W) := by
      rw [Nat.cast_sum]
      refine (sum_le_card_nsmul _ _ _ fun v _ => hE₀ v).trans (le_of_eq ?_)
      rw [card_univ, nsmul_eq_mul]
    rw [sum_deg G V'.blocks] at h1
    push_cast at h1
    have h2 : (Fintype.card W : ℝ) * (q * Fintype.card W) = q * (Fintype.card W : ℝ) ^ 2 := by ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_right q16 (sq_nonneg (Fintype.card W : ℝ))
    linarith
  -- the list
  have supp : ∀ p, d.sg p ≠ 0 → p.2 ∈ V := fun p hp => by
    rcases mem_union.1 (sg_ne hp) with h | h
    · exact (mem_sdiff.1 (V'.R_sub _ h)).1
    · exact (mem_sdiff.1 (V'.T_sub _ h)).1
  have kl : (K : ℝ) ≤ (Fintype.card W : ℝ) ^ (1 - 99 / 100 * a) := (by linarith : (K : ℝ) ≤ 3 * K).trans B1.kl
  obtain ⟨mv, l₀, R⟩ := HL W ι V E d.E₀ U d.sg (gapPlaces U) ((le_max_right _ _).trans hn) SE V'.blocks hΨ supp
    { val := sg_val
      row := fun i => (Nat.cast_le.2 (card_le_card fun v hv => sg_ne (p := (i, v)) (mem_filter.1 hv).2)).trans ((szr i).trans tl)
      col := fun v => (Nat.cast_le.2 (card_le_card fun i hi =>
        mem_filter.2 ⟨mem_univ _, sg_ne (p := (i, v)) (mem_filter.1 hi).2⟩)).trans ((szc v).trans tl) }
    { out := fun p hp => by
        have hp := (mem_filter.1 hp).2
        by_contra h
        rcases mem_union.1 (sg_ne h) with h | h
        · exact (mem_sdiff.1 (V'.R_sub _ h)).2 hp
        · exact (mem_sdiff.1 (V'.T_sub _ h)).2 hp
      row := fun i => by
        refine le_trans ?_ kl
        refine Nat.cast_le.2 ((card_le_card fun v hv => ?_).trans (SE.gaps.size i))
        exact (mem_filter.1 (mem_filter.1 hv).2).2
      col := fun v => by
        refine le_trans ?_ kl
        refine Nat.cast_le.2 ?_
        by_cases hv : v ∈ V
        · refine (card_le_card fun i hi => ?_).trans (SE.gaps.name_le v hv)
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hi).2).2⟩
        · refine (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ hi => ?_))).trans (Nat.zero_le _)
          exact hv (SE.gaps.sub i (mem_filter.1 hi).2) }
  have X := ctx_of SE V' R
  have Z := size_of (Q := 2 * (q * Fintype.card W)) SE V' R CLc hcard (by rw [qq']) (by rw [qq']; linarith)
    (fun i => by rw [qq']; exact (szr i).trans tQ) (fun v => by rw [qq']; exact (szc v).trans tQ) (fun v => by rw [qq']; exact hE₀ v)
  have ll : ∀ o ∈ l₀.filter (fun o => o.2.Nonempty), o ∈ l₀ := fun o ho => (mem_filter.1 ho).1
  obtain ⟨P, p1, p2, p3, p4, p5, p6, p7, p8⟩ := finish ha.1 B Cp1 HP Ckc (by rw [hq]) Z X
    (fun o ho => (R.ops.ok o (ll o ho)).label) fun o ho => (R.ops.ok o (ll o ho)).size
  exact ⟨P, p1, p2, p3, p4, p5, p6, p7, fun D hD => p8 D (cgen_nonempty (cgen_of R hD))⟩

end Resolutions.Inst
