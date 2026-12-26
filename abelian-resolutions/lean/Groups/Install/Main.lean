module

public import Groups.Install.Numbers

/-!
# Installation of the corrections

`StepInstall` (statement in `Steps.lean`): section 8 of the article.
-/

@[expose] public section

namespace Groups.Inst

open Finset Filter
open scoped Classical

/-- The interface of the paths with a larger constant. -/
theorem hasPaths_mono {M : Model} {Ck C C' : ℝ} (h : HasPaths M Ck C) (hC : C ≤ C') : HasPaths M Ck C' := by
  intro k e f s h1 h2 h3 h4
  obtain ⟨μ, m1, m2, m3, m4, m5, m6⟩ := h k e f s h1 h2 h3 h4
  have a : C * Real.log M.n ^ 2 ≤ C' * Real.log M.n ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  have b : C * Real.log M.n ^ 2 / M.n ≤ C' * Real.log M.n ^ 2 / M.n := div_le_div_of_nonneg_right a (Nat.cast_nonneg _)
  have b' : C * Real.log M.n ^ 2 / (M.n : ℝ) ^ 2 ≤ C' * Real.log M.n ^ 2 / (M.n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right a (sq_nonneg _)
  exact ⟨μ, m1, m2, fun o ho => ⟨(m3 o ho).1, (m3 o ho).2.trans a⟩, fun v hv => (m4 v hv).trans b, fun c => (m5 c).trans b,
    fun c hc => (m6 c hc).trans b'⟩

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ} {E : Finset M.Cell} {U : ι → Finset M.Nam}

theorem card_U (S : Setting M K E U) (i : ι) : (U i).card ≤ 3 * K := by
  rw [card_eq_sum_card_fiberwise (f := fun v : M.Nam => v.1) (t := univ) fun _ _ => mem_univ _]
  refine (sum_le_card_nsmul _ _ K fun k _ => ?_).trans (le_of_eq (by rw [card_univ, Fintype.card_fin, smul_eq_mul]))
  rw [S.kind i k]; exact S.kind_le i

theorem sg_ne {d : Draw M ι} {i : ι} {v : M.Nam} (h : d.sg (i, v) ≠ 0) : v ∈ d.R i ∪ d.T i := by
  unfold Draw.sg at h
  split_ifs at h with h1 h2
  · exact mem_union_right _ h1
  · exact mem_union_left _ h2.1
  · exact absurd rfl h

theorem sg_val (d : Draw M ι) (p : ι × M.Nam) : d.sg p = -1 ∨ d.sg p = 0 ∨ d.sg p = 1 := by
  unfold Draw.sg; split_ifs <;> simp

theorem sg_symbol {d : Draw M ι} (vt : ∀ i, ∀ v ∈ d.T i, v.1 ≠ 2) (i : ι) (x : M.α) : d.sg (i, (2, x)) = 0 := by
  unfold Draw.sg
  rw [if_neg fun h => vt i _ h rfl, if_neg fun h => h.2 rfl]

/-- The numerical conclusion for a given list. -/
theorem finish {d : Draw M ι} {l : Finset (Op M ι)} {a Cp Q : ℝ} {c₀ : ℕ} (ha : 0 < a) (B : Big a Cp K c₀ M.n) (Cp1 : 1 ≤ Cp)
    (HP : HasPaths M c₀ Cp) (hQ : Q = (M.n : ℝ) ^ (-(a / 13)) * M.n)
    (Z : Size E U d l K ⌊Q⌋₊ ⌊2 * Q⌋₊ ⌊4 * Q⌋₊ c₀) (X : Ctx U d l) (hk : ∀ o ∈ l, (o.2.card : ℝ) ≤ c₀ * Real.log M.n) :
    ∃ P : ι → Finset M.Cell, (∀ i, P i ⊆ E \ d.E₀) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i v, v ∈ U i ∨ v ∈ d.R i → M.deg (P i) v = 0) ∧ (∀ i, ∀ v ∈ d.T i, M.deg (P i) v = 2) ∧
      (∀ i v, v ∉ d.T i → M.deg (P i) v ≤ 1) ∧
      (∀ i, ((P i).card : ℝ) ≤ (43 + 66 * (c₀ : ℝ)) * Real.sqrt (qq a M.n) * M.n) ∧
      (∀ v, ((∑ i, M.deg (P i) v : ℕ) : ℝ) ≤ (43 + 66 * (c₀ : ℝ)) * Real.sqrt (qq a M.n) * M.n) ∧
      ∀ D : ι × M.Nam → ℤ, OpGen l D → ∃ P' : ι → Finset M.Cell, (∀ i j, i ≠ j → Disjoint (P' i) (P' j)) ∧
        univ.biUnion P' = univ.biUnion P ∧ ∀ i v, (M.deg (P' i) v : ℤ) = M.deg (P i) v - D (i, v) := by
  have np : (0 : ℝ) < M.n := by exact_mod_cast B.pos
  have nα : Nonempty M.α := Fintype.card_pos_iff.1 B.pos
  -- the numbers
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (M.n : ℝ) ^ (-(a / 13)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (M.n : ℝ) ^ (-(a / 26)) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have s0 : 0 < s := by rw [hs]; positivity
  have sq : s * s = q := by rw [hs, hq, ← Real.rpow_add np]; congr 1; ring
  have qq' : qq a M.n = q := by unfold qq; rw [hq]
  have sqr : Real.sqrt (qq a M.n) = s := by rw [qq', ← sq, Real.sqrt_mul_self s0.le]
  have n1 : (1 : ℝ) ≤ M.n := by exact_mod_cast B.pos
  have s1 : s ≤ 1 := by rw [hs]; exact Real.rpow_le_one_of_one_le_of_nonpos n1 (by linarith [ha])
  rw [← hq] at hQ
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = s * M.n := ⟨_, rfl⟩
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have KQ : 3 * (K : ℝ) + 2 ≤ Q := by rw [hQ, hq]; exact B.kq
  have Q1 : 1 ≤ Q := by linarith
  have QS : Q ≤ S := by
    rw [hQ, hS, ← sq]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left s0.le s1) np.le
  have S1 : 1 ≤ S := Q1.trans QS
  -- the conditions
  have Λ1 : 1 ≤ Cp * Real.log M.n ^ 2 := one_le_mul_of_one_le_of_one_le Cp1 (one_le_pow₀ B.log)
  have hkk : ((⌊(c₀ : ℝ) * Real.log M.n⌋₊ : ℕ) : ℝ) ≤ c₀ * Real.log M.n :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by linarith [B.log]))
  have hlam : ((⌊Cp * Real.log M.n ^ 2⌋₊ : ℕ) : ℝ) ≤ Cp * Real.log M.n ^ 2 := Nat.floor_le (by linarith)
  have c0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  have wQ : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have SQ : S * S = Q * M.n := by rw [hS, hQ, ← sq]; ring
  have sl := B.sl
  rw [← hs] at sl
  obtain ⟨P, p1, p2, p3, p4, p5, p6, p7, p8⟩ := conclusion (cap₁ := 16 * ⌊2 * Q⌋₊ + 1) (ov₁ := M.n / 4 + 1) (cap₂ := ⌈S⌉₊)
    (lam := ⌊Cp * Real.log M.n ^ 2⌋₊) (ov₂ := ⌈6 * c₀ * (Cp * Real.log M.n ^ 2) * S⌉₊)
    (kk := ⌊(c₀ : ℝ) * Real.log M.n⌋₊) HP Z X (Nat.succ_pos _) (by
      have h : M.n ≤ (M.n / 4 + 1) * 4 := by omega
      calc M.n * (2 * ⌊2 * Q⌋₊) * 2 = M.n * (4 * ⌊2 * Q⌋₊) := by ring
        _ ≤ ((M.n / 4 + 1) * 4) * (4 * ⌊2 * Q⌋₊) := Nat.mul_le_mul_right _ h
        _ = (M.n / 4 + 1) * (16 * ⌊2 * Q⌋₊) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _))
    (tot_one (by linarith) (by linarith) (by
      have := mul_le_mul_of_nonneg_right B.qs np.le
      rw [← hq] at this
      rw [hQ]; linarith))
    (fun o ho => Nat.le_floor (hk o ho)) hkk
    (Nat.lt_floor_add_one _) (Nat.ceil_pos.2 (by linarith)) (by
      have h1 : ((M.n * (⌊2 * Q⌋₊ * c₀) * (3 * ⌊Cp * Real.log M.n ^ 2⌋₊) : ℕ) : ℝ) ≤
          ((⌈6 * c₀ * (Cp * Real.log M.n ^ 2) * S⌉₊ * ⌈S⌉₊ : ℕ) : ℝ) := by
        push_cast
        calc (M.n : ℝ) * (⌊2 * Q⌋₊ * c₀) * (3 * ⌊Cp * Real.log M.n ^ 2⌋₊) ≤
              M.n * (2 * Q * c₀) * (3 * (Cp * Real.log M.n ^ 2)) := by gcongr
          _ = (6 * c₀ * (Cp * Real.log M.n ^ 2) * S) * S := by
              have : 6 * c₀ * (Cp * Real.log M.n ^ 2) * S * S = 6 * c₀ * (Cp * Real.log M.n ^ 2) * (S * S) := by ring
              rw [this, SQ]; ring
          _ ≤ _ := mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by linarith) (Nat.cast_nonneg _)
      exact_mod_cast h1) (by linarith)
    (tot_two B.pos hS S1 Q1 QS (by linarith) Λ1 hlam hkk sl)
  have sΛ : s * (Cp * Real.log M.n ^ 2) ≤ 1 := by
    have h1 : 1 ≤ (25 + 26 * c₀) * (Cp * Real.log M.n ^ 2) + (43 + 66 * c₀) * (1 + 4 * (c₀ * Real.log M.n)) := by
      have z1 : 0 ≤ (c₀ : ℝ) * (Cp * Real.log M.n ^ 2) := mul_nonneg c0 (by linarith)
      have z2 : 0 ≤ (43 + 66 * (c₀ : ℝ)) * (1 + 4 * (c₀ * Real.log M.n)) := by
        have := mul_nonneg c0 (by linarith [B.log] : 0 ≤ Real.log M.n)
        positivity
      linarith
    exact (le_mul_of_one_le_right (mul_nonneg s0.le (by linarith)) h1).trans sl.le
  refine ⟨P, p1, p2, p3, p4, p5, fun i => ?_, fun v => ?_, p8⟩
  · rw [sqr]
    refine (Nat.cast_le (α := ℝ).2 (p6 i)).trans ?_
    push_cast
    have h1 : (⌊2 * Q⌋₊ : ℝ) * c₀ * ⌊Cp * Real.log M.n ^ 2⌋₊ ≤ 2 * Q * c₀ * (Cp * Real.log M.n ^ 2) := by gcongr
    have h2 : 2 * Q * c₀ * (Cp * Real.log M.n ^ 2) = 2 * c₀ * S * (s * (Cp * Real.log M.n ^ 2)) := by
      rw [hQ, hS, ← sq]; ring
    have h3 : 2 * c₀ * S * (s * (Cp * Real.log M.n ^ 2)) ≤ 2 * c₀ * S * 1 :=
      mul_le_mul_of_nonneg_left sΛ (by positivity)
    have h4 : (43 + 66 * (c₀ : ℝ)) * s * M.n = 43 * S + 66 * (c₀ * S) := by rw [hS]; ring
    have h5 : 0 ≤ (c₀ : ℝ) * S := mul_nonneg c0 (by linarith)
    rw [h4]; linarith
  · rw [sqr]
    refine (Nat.cast_le (α := ℝ).2 (p7 v)).trans ?_
    push_cast
    have h1 : (⌈S⌉₊ : ℝ) ≤ S + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have h2 : (⌊2 * Q⌋₊ : ℝ) * c₀ ≤ 2 * S * c₀ := mul_le_mul_of_nonneg_right (by linarith) c0
    have h3 : (c₀ : ℝ) ≤ S * c₀ := le_mul_of_one_le_left c0 S1
    have h4 : (43 + 66 * (c₀ : ℝ)) * s * M.n = 43 * S + 66 * (S * c₀) := by rw [hS]; ring
    rw [h4]; linarith

theorem stepInstall : StepInstall := by
  intro HL a ha
  obtain ⟨CL, nL, HL⟩ := HL a ha
  refine ⟨(⌈CL⌉₊ : ℕ), fun Cp₀ K => ⟨43 + 66 * (⌈CL⌉₊ : ℕ), ?_⟩⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, c₀ = ⌈CL⌉₊ := ⟨_, rfl⟩
  rw [← hc₀]
  have CLc : CL ≤ c₀ := by rw [hc₀]; exact Nat.le_ceil _
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = max Cp₀ 1 := ⟨_, rfl⟩
  have Cp1 : 1 ≤ Cp := by rw [hCp]; exact le_max_right _ _
  have a1 : a ≤ 1 / 10 := ha.2.trans (by norm_num)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ev_big ha.1 a1 Cp1 K c₀)
  refine ⟨max n₀ nL, ?_⟩
  intro M hn HP ι _ _ E U d SE V Sz
  have B := hn₀ M.n ((le_max_left _ _).trans hn)
  have HP := hasPaths_mono HP (show Cp₀ ≤ Cp by rw [hCp]; exact le_max_left _ _)
  have np : (0 : ℝ) < M.n := by exact_mod_cast B.pos
  have hι : Fintype.card ι = M.n := SE.card
  have nα : Nonempty M.α := Fintype.card_pos_iff.1 B.pos
  -- the numbers
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (M.n : ℝ) ^ (-(a / 13)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (M.n : ℝ) ^ (-(a / 26)) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have s0 : 0 < s := by rw [hs]; positivity
  have sq : s * s = q := by rw [hs, hq, ← Real.rpow_add np]; congr 1; ring
  have qq' : qq a M.n = q := by unfold qq; rw [hq]
  have sqr : Real.sqrt (qq a M.n) = s := by rw [qq', ← sq, Real.sqrt_mul_self s0.le]
  have n1 : (1 : ℝ) ≤ M.n := by exact_mod_cast B.pos
  have s1 : s ≤ 1 := by rw [hs]; exact Real.rpow_le_one_of_one_le_of_nonpos n1 (by linarith [ha.1])
  have tt4 : pp a M.n = (M.n : ℝ) ^ (-(4 * a)) := by
    unfold pp tt; rw [← Real.rpow_natCast, ← Real.rpow_mul np.le]; congr 1; push_cast; ring
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = q * M.n := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = s * M.n := ⟨_, rfl⟩
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have KQ : 3 * (K : ℝ) + 2 ≤ Q := by rw [hQ, hq]; exact B.kq
  have Q1 : 1 ≤ Q := by linarith
  have QS : Q ≤ S := by
    rw [hQ, hS, ← sq]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left s0.le s1) np.le
  have S1 : 1 ≤ S := Q1.trans QS
  have tQ : 6 * tt a M.n * M.n ≤ Q := by
    rw [hQ, hq]; exact mul_le_mul_of_nonneg_right B.tq np.le
  -- the list
  have szr : ∀ i, ((d.R i ∪ d.T i).card : ℝ) ≤ 6 * tt a M.n * M.n := Sz.le_class
  have szc : ∀ v, ((univ.filter fun i => v ∈ d.R i ∪ d.T i).card : ℝ) ≤ 6 * tt a M.n * M.n := Sz.le_name
  have tl : 6 * tt a M.n * M.n ≤ (M.n : ℝ) ^ (1 - 99 / 100 * a) := by
    refine le_trans (le_of_eq ?_) B.tl; unfold tt; ring
  obtain ⟨l₀, l1, l2, l3, l4, l5, l6, l7⟩ := HL M ι d.sg (univ.filter fun p : ι × M.Nam => p.2 ∈ U p.1)
    ((le_max_right _ _).trans hn) hι (sg_symbol V.vert)
    { val := sg_val d
      row := fun i => (Nat.cast_le.2 (card_le_card fun v hv => sg_ne (mem_filter.1 hv).2)).trans ((szr i).trans tl)
      col := fun v => (Nat.cast_le.2 (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, sg_ne (mem_filter.1 hi).2⟩)).trans
        ((szc v).trans tl) }
    { out := fun p hp => by
        have hp := (mem_filter.1 hp).2
        by_contra h
        rcases mem_union.1 (sg_ne (i := p.1) (v := p.2) h) with h | h
        · exact disjoint_left.1 (V.R_out p.1) h hp
        · exact disjoint_left.1 (V.T_out p.1) h hp
      row := fun i => by
        refine le_trans ?_ B.kl
        have : (univ.filter fun v => (i, v) ∈ univ.filter fun p : ι × M.Nam => p.2 ∈ U p.1).card ≤ 3 * K := by
          refine le_trans (card_le_card fun v hv => ?_) (card_U SE i)
          have h1 := (mem_filter.1 hv).2
          exact (mem_filter.1 h1).2
        exact_mod_cast this
      col := fun v => by
        refine le_trans ?_ (le_trans (by linarith : (K : ℝ) ≤ 3 * K) B.kl)
        have : (univ.filter fun i => (i, v) ∈ univ.filter fun p : ι × M.Nam => p.2 ∈ U p.1).card ≤ K := by
          refine (card_le_card fun i hi => ?_).trans ((SE.name v).symm.le.trans (SE.name_le v))
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hi).2).2⟩
        exact_mod_cast this }
  obtain ⟨l, hl⟩ : ∃ l, l = l₀.filter fun o => o.2.Nonempty := ⟨_, rfl⟩
  have ll : ∀ o ∈ l, o ∈ l₀ := fun o ho => by rw [hl] at ho; exact (mem_filter.1 ho).1
  have X : Ctx U d l :=
    { row := fun o ho => (l1 o (ll o ho)).ne
      ne := fun o ho => by rw [hl] at ho; exact (mem_filter.1 ho).2
      side := fun o ho => (l1 o (ll o ho)).side
      diff := fun o ho => (l1 o (ll o ho)).diff
      diff' := fun o ho => (l1 o (ll o ho)).diff'
      label := fun o ho => (l1 o (ll o ho)).label
      pos := fun o ho p hp => by
        have h := (l3 o (ll o ho) p).1 hp
        refine ⟨fun q => h.2 (mem_filter.2 ⟨mem_univ _, q⟩), fun q => h.1 ?_⟩
        have vx : p.2.1 ≠ 2 := by
          obtain ⟨r, hr, e | e⟩ := hp
          · rw [e]; exact ((l1 o (ll o ho)).side r hr).2
          · rw [e]; intro z; exact ((l1 o (ll o ho)).side r hr).2 (((l1 o (ll o ho)).side r hr).1.trans z)
        unfold Draw.sg
        rw [if_neg fun t => disjoint_left.1 (V.disj p.1) q t, if_pos ⟨q, vx⟩]
      uniq := fun p j o ho o' ho' h1 h2 h3 h4 =>
        card_le_one.1 (l5 p j) o (mem_filter.2 ⟨ll o ho, h1, h2⟩) o' (mem_filter.2 ⟨ll o' ho', h3, h4⟩)
      T_out := V.T_out
      disj := V.disj
      vert := V.vert }
  have W1 : ∀ i, ((WW d l i).card : ℝ) ≤ 2 * Q := by
    intro i
    have sub : WW d l i ⊆ (d.R i ∪ d.T i) ∪ univ.filter fun v => ∃ o ∈ l₀, o.Pos (i, v) ∨ o.Neg (i, v) := by
      intro v hv
      rcases mem_WW.1 hv with h | h | ⟨o, ho, h⟩
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_left _ (mem_union_left _ h.1)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, o, ll o ho, h⟩)
    have h1 := Nat.cast_le (α := ℝ).2 ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.cast_add] at h1
    have h2 := (szr i).trans tQ
    have h3 := l6 i
    rw [qq', ← hQ] at h3
    have e : (univ.filter fun v => ∃ o ∈ l₀, o.Pos (i, v) ∨ o.Neg (i, v)).card =
        (univ.filter fun v => ∃ o ∈ l₀, o.Pos (i, v) ∨ o.Neg (i, v)).card := rfl
    linarith
  have W2 : ∀ v, ((univ.filter fun i => v ∈ WW d l i).card : ℝ) ≤ 2 * Q := by
    intro v
    have sub : (univ.filter fun i => v ∈ WW d l i) ⊆ (univ.filter fun i => v ∈ d.R i ∪ d.T i) ∪
        univ.filter fun i => ∃ o ∈ l₀, o.Pos (i, v) ∨ o.Neg (i, v) := by
      intro i hi
      rcases mem_WW.1 (mem_filter.1 hi).2 with h | h | ⟨o, ho, h⟩
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, mem_union_right _ h⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, mem_union_left _ h.1⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, o, ll o ho, h⟩)
    have h1 := Nat.cast_le (α := ℝ).2 ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.cast_add] at h1
    have h2 := (szc v).trans tQ
    have h3 := l7 v
    rw [qq', ← hQ] at h3
    linarith
  have Z : Size E U d l K ⌊Q⌋₊ ⌊2 * Q⌋₊ ⌊4 * Q⌋₊ c₀ :=
    { card := hι
      miss := SE.name_le
      res := fun v => Nat.le_floor (by
        have h1 := (abs_le.1 (Sz.cells v)).2
        have h2 := B.pq
        rw [← hq, ← hQ, ← tt4] at h2
        linarith)
      row := fun i => Nat.le_floor (W1 i)
      col := fun v => Nat.le_floor (W2 v)
      bad := fun i => Nat.le_floor (by
        have h1 := Nat.cast_le (α := ℝ).2 ((card_union_le (U i ∪ d.R i) (WW d l i)).trans
          (Nat.add_le_add_right (card_union_le _ _) _))
        rw [Nat.cast_add, Nat.cast_add] at h1
        have h2 : ((U i).card : ℝ) ≤ 3 * K := by exact_mod_cast card_U SE i
        have h3 : ((d.R i).card : ℝ) ≤ Q :=
          (Nat.cast_le.2 (card_le_card subset_union_left)).trans ((szr i).trans tQ)
        have h4 := W1 i
        change ((U i ∪ d.R i ∪ WW d l i).card : ℝ) ≤ _
        linarith)
      mult := fun p => by
        have h1 : (((l.filter fun o => o.Pos p ∨ o.Neg p).card : ℕ) : ℝ) ≤ c₀ := by
          refine le_trans (Nat.cast_le.2 (card_le_card fun o ho => ?_)) ((l4 p).trans CLc)
          exact mem_filter.2 ⟨ll o (mem_filter.1 ho).1, (mem_filter.1 ho).2⟩
        exact_mod_cast h1 }
  obtain ⟨P, p1, p2, p3, p4, p5, p6, p7, p8⟩ := finish ha.1 B Cp1 HP (hQ.trans (by rw [hq])) Z X fun o ho =>
    ((l1 o (ll o ho)).size).trans (mul_le_mul_of_nonneg_right CLc (by linarith [B.log]))
  exact ⟨P, p1, p2, p3, p4, p5, p6, p7, fun D hD => p8 D (by rw [hl]; exact opGen_nonempty (l2 D hD))⟩

end Groups.Inst
