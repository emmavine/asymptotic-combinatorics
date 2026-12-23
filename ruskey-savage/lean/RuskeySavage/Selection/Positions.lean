module

public import RuskeySavage.Selection.LevelBlocks
public import RuskeySavage.Selection.FictitiousLeaves

@[expose] public section

/-!
# The positions of the interval law

The positions are built in `Selection/LevelBlocks.lean`, on the forest of the datum augmented with a fictitious leaf at
every special end (`Selection/FictitiousLeaves.lean`, vertex type `V n ⊕ V n`). This file defines the selection and the set of
unresolved vertices of a configuration of letters, and proves everything that `ReadingsCore` asks about them except (T4) and
(T6). `TestsExist` gathers what remains: certificate families, orders of the trials, a relation of forbidden pairs which
watches one vertex along every history, and (T4) and (T6) for the resulting law.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SForest

section Generic

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Setup

variable (S : Setup V)

/-! ## The state of a configuration -/

/-- The vertices whose parent edge is selected. -/
noncomputable def selv (ω : Fin S.N → Letter V) : Finset V :=
  univ.biUnion fun r => (S.sl (S.words ω r).1).filter fun j => S.lv j = r ∧ S.F.par j ≠ none

noncomputable def outG (ω : Fin S.N → Letter V) : Finset (Sym2 V) := (S.selv ω).image S.F.pe

/-- The late doubles. -/
noncomputable def outT (ω : Fin S.N → Letter V) : Finset V :=
  univ.biUnion fun r => (flate S.es S.m (S.words ω r).1 ∪ flate S.es S.m (S.words ω r).2).filter
    fun v => S.lv v = r

lemma mem_selv (ω) (j : V) : j ∈ S.selv ω ↔ j ∈ S.sl (S.words ω (S.lv j)).1 ∧ S.F.par j ≠ none := by
  unfold selv
  simp only [mem_biUnion, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨r, h, rfl, p⟩
    exact ⟨h, p⟩
  · rintro ⟨h, p⟩
    exact ⟨S.lv j, h, rfl, p⟩

lemma mem_outT (ω) (v : V) : v ∈ S.outT ω ↔
    v ∈ flate S.es S.m (S.words ω (S.lv v)).1 ∨ v ∈ flate S.es S.m (S.words ω (S.lv v)).2 := by
  unfold outT
  simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_union]
  constructor
  · rintro ⟨r, h, rfl⟩
    exact h
  · intro h
    exact ⟨S.lv v, h, rfl⟩

lemma words_agree {r : Fin S.R} {ω ω' : Fin S.N → Letter V}
    (e : ∀ p ∈ univ.filter (fun p => S.blk p = r.val), ω p = ω' p) : S.words ω r = S.words ω' r := by
  have : ∀ z, ω (S.pos (r, z)) = ω' (S.pos (r, z)) := fun z =>
    e _ (mem_filter.2 ⟨mem_univ _, S.blk_pos r z⟩)
  exact Prod.ext (funext fun t => this _) (funext fun t => this _)

/-! ## The law of the selection -/

lemma sum_fst_all (g : (Fin S.R → S.Word) → ℝ) :
    ∑ W : Fin S.R → S.Word × S.Word, (∏ r, S.Pb r (W r)) * g (fun r => (W r).1) =
      ∑ A : Fin S.R → S.Word, (∏ r, S.Po r (A r)) * g A := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin S.R) (fun _ => S.Word) (fun _ => S.Word)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun A _ => ?_
  change ∑ B : Fin S.R → S.Word, (∏ r, S.Pb r (A r, B r)) * g A = _
  rw [← sum_mul, ← Fintype.prod_sum fun r b => S.Pb r (A r, b)]
  simp only [S.Pb_left]

/-- The product of the local conditional laws of the level `r`. -/
noncomputable def Kr (r : Fin S.R) (T : Finset V) : ℝ :=
  ∏ u, (lf S.F S.lv S.hlv r).kern u (decide (u ∈ T)) T

/-- The vertices with a parent in the level `r`. -/
def Nr (r : Fin S.R) : Finset V := S.F.nonroot.filter fun v => S.lv v = r

lemma Wr_eq (r : Fin S.R) (T : Finset V) : S.Wr r T = if T ∈ (S.Nr r).powerset then S.Kr r T else 0 := by
  have := S.po_sel r fun U => if U = T then 1 else 0
  unfold Wr
  rw [this]
  simp only [mul_ite, mul_one, mul_zero]
  unfold Nr Kr
  exact sum_ite_eq' _ _ _

lemma Kr_prod (C : Fin S.R → Finset V) (hC : ∀ r, C r ⊆ S.Nr r) :
    ∏ r, S.Kr r (C r) = ∏ u, S.F.kern u (decide (u ∈ univ.biUnion C)) (univ.biUnion C) := by
  unfold Kr
  rw [prod_comm]
  refine prod_congr rfl fun u _ => ?_
  have level : ∀ r, ∀ j ∈ C r, S.lv j = r := fun r j hj => (mem_filter.1 (hC r hj)).2
  have mem : ∀ j, j ∈ univ.biUnion C ↔ j ∈ C (S.lv j) := by
    intro j
    rw [mem_biUnion]
    constructor
    · rintro ⟨r, -, h⟩
      rwa [level r j h]
    · exact fun h => ⟨_, mem_univ _, h⟩
  refine (Fintype.prod_eq_single (S.lv u) fun r hr => ?_).trans ?_
  · unfold lf
    exact restrict_kern_out S.F _ _ (fun c => hr c.symm) _ _
  have e := restrict_kern_in S.F (fun v => S.lv v = S.lv u) (lv_stable S.hlv _) (u := u) rfl
    (decide (u ∈ C (S.lv u))) (C (S.lv u))
  refine e.trans ?_
  rw [show decide (u ∈ C (S.lv u)) = decide (u ∈ univ.biUnion C) by simp only [mem]]
  unfold kern
  refine sum_congr rfl fun z _ => ?_
  have iff : (∀ j ∈ S.F.ch u, S.F.outv u (decide (u ∈ univ.biUnion C)) z.1 z.2 j = decide (j ∈ C (S.lv u))) ↔
      (∀ j ∈ S.F.ch u, S.F.outv u (decide (u ∈ univ.biUnion C)) z.1 z.2 j = decide (j ∈ univ.biUnion C)) := by
    refine forall₂_congr fun j hj => ?_
    have l : S.lv j = S.lv u := S.hlv j u (S.F.mem_ch.1 hj)
    simp only [mem j, l]
  simp only [iff]

/-- **The law of the selection** of all the blocks is that of a reading of `F`. -/
theorem law_outG (h : Finset (Sym2 V) → ℝ) :
    ∑ ω, S.Pi ω * h (S.outG ω) =
      Dist.ex (S.F.runAll (trials S.up S.down) SForest.init) (fun r => h ((SForest.sel r.1).image S.F.pe)) := by
  classical
  set g' : (Fin S.R → Finset V) → ℝ := fun C =>
    h ((univ.biUnion fun r => (C r).filter fun j => S.lv j = r ∧ S.F.par j ≠ none).image S.F.pe) with hg'
  have A : ∑ ω, S.Pi ω * h (S.outG ω) =
      ∑ A : Fin S.R → S.Word, (∏ r, S.Po r (A r)) * g' (fun r => S.sl (A r)) := by
    rw [S.sum_Pi (fun ω => h (S.outG ω)) (fun W => g' (fun r => S.sl (W r).1)) fun _ => rfl]
    exact S.sum_fst_all fun A => g' fun r => S.sl (A r)
  have B : ∑ A : Fin S.R → S.Word, (∏ r, S.Po r (A r)) * g' (fun r => S.sl (A r)) =
      ∑ C : Fin S.R → Finset V, (∏ r, S.Wr r (C r)) * g' C := by
    have : ∀ A : Fin S.R → S.Word, (∏ r, S.Po r (A r)) * g' (fun r => S.sl (A r)) =
        ∑ C : Fin S.R → Finset V, (∏ r, S.Po r (A r) * (if S.sl (A r) = C r then 1 else 0)) * g' C := by
      intro A
      rw [Fintype.sum_eq_single fun r => S.sl (A r)]
      · simp
      · intro C hC
        obtain ⟨r, hr⟩ := Function.ne_iff.1 hC
        rw [prod_eq_zero (mem_univ r) (by rw [if_neg (Ne.symm hr), mul_zero]), zero_mul]
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun C _ => ?_
    rw [← sum_mul, ← Fintype.prod_sum fun r a => S.Po r a * (if S.sl a = C r then 1 else 0)]
    rfl
  have C : ∑ C : Fin S.R → Finset V, (∏ r, S.Wr r (C r)) * g' C =
      ∑ C ∈ Fintype.piFinset (fun r => (S.Nr r).powerset), (∏ r, S.Kr r (C r)) * g' C := by
    symm
    refine Eq.trans (sum_congr rfl fun C hC => ?_) (sum_subset (subset_univ _) fun C _ hC => ?_)
    · rw [Fintype.mem_piFinset] at hC
      congr 1
      exact prod_congr rfl fun r _ => by rw [S.Wr_eq, if_pos (hC r)]
    · rw [Fintype.mem_piFinset] at hC
      push Not at hC
      obtain ⟨r, hr⟩ := hC
      rw [prod_eq_zero (mem_univ r) (by rw [S.Wr_eq, if_neg hr]), zero_mul]
  have D : ∑ C ∈ Fintype.piFinset (fun r => (S.Nr r).powerset), (∏ r, S.Kr r (C r)) * g' C =
      ∑ T ∈ S.F.nonroot.powerset, (∏ u, S.F.kern u (decide (u ∈ T)) T) * h (T.image S.F.pe) := by
    have sub : ∀ C ∈ Fintype.piFinset (fun r => (S.Nr r).powerset), ∀ r, C r ⊆ S.Nr r := fun C hC r =>
      mem_powerset.1 (Fintype.mem_piFinset.1 hC r)
    refine sum_bij' (fun C _ => univ.biUnion C) (fun T _ => fun r => T.filter fun v => S.lv v = r)
      ?_ ?_ ?_ ?_ ?_
    · intro C hC
      rw [mem_powerset]
      intro j hj
      obtain ⟨r, -, h'⟩ := mem_biUnion.1 hj
      exact (mem_filter.1 (sub C hC r h')).1
    · intro T hT
      rw [Fintype.mem_piFinset]
      intro r
      rw [mem_powerset]
      intro j hj
      rw [mem_filter] at hj
      exact mem_filter.2 ⟨mem_powerset.1 hT hj.1, hj.2⟩
    · intro C hC
      funext r
      ext j
      rw [mem_filter, mem_biUnion]
      constructor
      · rintro ⟨⟨r', -, h'⟩, e⟩
        have : S.lv j = r' := (mem_filter.1 (sub C hC r' h')).2
        rwa [← e, this]
      · intro h'
        exact ⟨⟨r, mem_univ _, h'⟩, (mem_filter.1 (sub C hC r h')).2⟩
    · intro T _
      ext j
      simp
    · intro C hC
      rw [S.Kr_prod C (sub C hC)]
      congr 1
      simp only [hg']
      congr 2
      ext j
      simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      refine exists_congr fun r => ⟨fun c => c.1, fun c => ?_⟩
      have m := mem_filter.1 (sub C hC r c)
      exact ⟨c, m.2, S.F.mem_nonroot.1 m.1⟩
  rw [A, B, C, D, S.F.reading_law S.O fun T _ => h (T.image S.F.pe)]
  symm
  have : ∀ P C, S.F.hw P C * h ((S.F.takenSet P C).image S.F.pe) = ∑ T ∈ S.F.nonroot.powerset,
      S.F.hw P C * (if S.F.takenSet P C = T then 1 else 0) * h (T.image S.F.pe) := by
    intro P C
    have sub : S.F.takenSet P C ∈ S.F.nonroot.powerset := by
      refine mem_powerset.2 fun j hj => S.F.mem_nonroot.2 fun r => ?_
      rw [takenSet, mem_filter, S.F.taken_root P C r] at hj
      exact Bool.noConfusion hj.2
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [sum_ite_eq S.F.nonroot.powerset, if_pos sub]
  simp only [this]
  rw [sum_congr rfl fun P _ => sum_comm, sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [← S.F.takenSet_law (S := T) fun j hj => S.F.mem_nonroot.1 (mem_powerset.1 hT hj), sum_mul]
  exact sum_congr rfl fun P _ => by rw [sum_mul]

/-! ## The late doubles -/

/-- A vertex in a late position of the odd word is a double of the odd parity, and similarly. -/
lemma late_odd {r : Fin S.R} {a : S.Word} (ha : 0 < S.Po r a) {v : V} (hv : v ∈ flate S.es S.m a) :
    ∃ c P C, 0 < ((S.Ko r).G c).hw P C ∧ ((S.Ko r).G c).takenSet P C = S.sl a ∧
      v ∈ ((S.Ko r).G c).dblSet P C := by
  obtain ⟨c, P, C, w, t, d⟩ := support (S.Ko r) S.m S.Δ (S.Oo r) S.Δ0 S.Δ1 ha
  exact ⟨c, P, C, w, t, d ▸ mem_union_right _ hv⟩

lemma late_even {r : Fin S.R} {b : S.Word} (hb : 0 < S.Pe r b) {v : V} (hv : v ∈ flate S.es S.m b) :
    ∃ c P C, 0 < ((S.Ke r).G c).hw P C ∧ ((S.Ke r).G c).takenSet P C = S.sl b ∧
      v ∈ ((S.Ke r).G c).dblSet P C := by
  obtain ⟨c, P, C, w, t, d⟩ := support (S.Ke r) S.m S.Δ (S.Oe r) S.Δ0 S.Δ1 hb
  exact ⟨c, P, C, w, t, d ▸ mem_union_right _ hv⟩

/-- What a double of a forest of a family says about `F`. -/
lemma double_edges {F' : SForest V} {qb : ℝ} (K : CertFam F' qb) (c : Finset V) (P : V → Option V)
    (C : V → Bool) (hw : 0 < (K.G c).hw P C) {v : V} (hv : v ∈ (K.G c).dblSet P C) :
    0 < F'.q v ∧ F'.isP v = true ∧ v ∈ (K.G c).takenSet P C ∧
      ∃ d, F'.par d = some v ∧ d ∈ (K.G c).takenSet P C ∧
        ∀ j, F'.par j = some v → j ∈ (K.G c).takenSet P C → j = d := by
  unfold dblSet at hv
  rw [mem_filter] at hv
  obtain ⟨-, hP, hq, ht, hC⟩ := hv
  have mu : (K.G c).muPick v (P v) ≠ 0 := by
    intro z
    refine hw.ne' ?_
    unfold SForest.hw
    rw [prod_eq_zero (mem_univ v) z, zero_mul]
  obtain ⟨d, hd, pd⟩ : ∃ d, P v = some d ∧ (K.G c).par d = some v := by
    cases h : P v with
    | none =>
      rw [h] at mu
      exact absurd (if_pos hq) mu
    | some d =>
      refine ⟨d, rfl, ?_⟩
      by_contra n
      rw [h] at mu
      exact mu (if_neg n)
  have taken : ∀ j, j ∈ (K.G c).takenSet P C ↔ (K.G c).taken P C j = true := fun j => by
    simp [takenSet]
  have td : (K.G c).taken P C d = true := by
    rw [(K.G c).taken_child P C pd]
    simp [outv, hq, ht, hC, hd]
  refine ⟨K.qpos c v hq, K.isP_eq c ▸ hP, (taken v).2 ht, d, K.par_eq c ▸ pd, (taken d).2 td,
    fun j pj tj => ?_⟩
  exact ((K.G c).designated_edges hq pd P C hd).1 j (by rw [K.par_eq]; exact pj) ((taken j).1 tj)

/-! ## Marginal and exponential moment of the late set -/

lemma late_block {F' : SForest V} {qb : ℝ} (K : CertFam F' qb) {up down : List V} (O : F'.Orders up down)
    (U : Finset V) :
    ∑ w, rp K (trials up down) S.m S.Δ w * Real.exp (4 * ((flate _ S.m w ∩ U).card : ℝ)) ≤
      Real.exp ((Real.exp 4 - 1) * (1 - S.Δ) ^ S.m * U.card) := by
  have b : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have ρ0 : (0 : ℝ) ≤ (1 - S.Δ) ^ S.m := pow_nonneg (by linarith [S.Δ1]) _
  have e : ∀ n : ℕ, Real.exp (4 * (n : ℝ)) = Real.exp 4 ^ n := fun n => by
    rw [mul_comm, Real.exp_nat_mul]
  simp only [e]
  refine (late_exp K S.m S.Δ O S.Δ0 S.Δ1 b U).trans ?_
  rw [mul_comm _ (U.card : ℝ), Real.exp_nat_mul]
  refine pow_le_pow_left₀ ?_ ?_ _
  · have := mul_nonneg (sub_nonneg.2 b) ρ0; linarith
  · rw [add_comm]; exact Real.add_one_le_exp _

lemma late_one {F' : SForest V} {qb : ℝ} (K : CertFam F' qb) {up down : List V} (O : F'.Orders up down)
    (v : V) :
    ∑ w, rp K (trials up down) S.m S.Δ w * (if v ∈ flate _ S.m w then (1 : ℝ) else 0) ≤
      (1 - S.Δ) ^ S.m := by
  have := late_exp K S.m S.Δ O S.Δ0 S.Δ1 (b := 2) one_le_two {v}
  have e : ∀ w : Fin (rlen (trials up down) S.m) → Letter V, (2 : ℝ) ^ (flate _ S.m w ∩ {v}).card =
      1 + (if v ∈ flate _ S.m w then (1 : ℝ) else 0) := by
    intro w
    split_ifs with h
    · rw [inter_singleton_of_mem h]; norm_num
    · rw [inter_singleton_of_notMem h]; norm_num
  simp only [e, mul_add, mul_one, sum_add_distrib, rp_sum, card_singleton, pow_one] at this
  linarith

/-- The late set restricted to vertices of the level `r` never has two parities at once. -/
lemma sum_late_one (v : V) (side : (lf S.F S.lv S.hlv (S.lv v)).isP v = true ∨
    (lfo S.F S.lv S.hlv S.h36 (S.lv v)).isP v = true) :
    ∑ ω, S.Pi ω * (if v ∈ S.outT ω then (1 : ℝ) else 0) ≤ (1 - S.Δ) ^ S.m := by
  rw [S.sum_block (S.lv v) _ (fun z => if v ∈ flate S.es S.m z.1 ∨ v ∈ flate S.es S.m z.2 then 1 else 0)
    fun ω => by simp only [mem_outT]]
  rcases side with h | h
  · have no : ∀ z, S.Pb (S.lv v) z * (if v ∈ flate S.es S.m z.1 ∨ v ∈ flate S.es S.m z.2 then (1 : ℝ) else 0) =
        S.Pb (S.lv v) z * (if v ∈ flate S.es S.m z.2 then 1 else 0) := by
      intro z
      rcases eq_or_lt_of_le (S.Pb_nonneg (S.lv v) z) with c | c
      · rw [← c, zero_mul, zero_mul]
      congr 1
      have : v ∉ flate S.es S.m z.1 := by
        intro m
        obtain ⟨c', P, C, w, -, d⟩ := S.late_odd (S.Pb_pos c).1 m
        have := (double_edges (S.Ko _) c' P C w d).2.1
        change (!(lf S.F S.lv S.hlv (S.lv v)).isP v) = true at this
        rw [h] at this
        exact Bool.noConfusion this
      simp [this]
    simp only [no]
    rw [S.Pb_snd _ fun b => if v ∈ flate S.es S.m b then (1 : ℝ) else 0]
    exact S.late_one (S.Ke _) (S.Oe _) v
  · have no : ∀ z, S.Pb (S.lv v) z * (if v ∈ flate S.es S.m z.1 ∨ v ∈ flate S.es S.m z.2 then (1 : ℝ) else 0) =
        S.Pb (S.lv v) z * (if v ∈ flate S.es S.m z.1 then 1 else 0) := by
      intro z
      rcases eq_or_lt_of_le (S.Pb_nonneg (S.lv v) z) with c | c
      · rw [← c, zero_mul, zero_mul]
      congr 1
      have : v ∉ flate S.es S.m z.2 := by
        intro m
        obtain ⟨c', P, C, w, -, d⟩ := S.late_even (S.Pb_pos c).2.1 m
        have := (double_edges (S.Ke _) c' P C w d).2.1
        change (!(lf S.F S.lv S.hlv (S.lv v)).isP v) = true at h
        rw [this] at h
        exact Bool.noConfusion h
      simp [this]
    simp only [no]
    rw [S.Pb_fst _ fun a => if v ∈ flate S.es S.m a then (1 : ℝ) else 0]
    exact S.late_one (S.Ko _) (S.Oo _) v

lemma sum_late_exp (r : Fin S.R) (U : Finset V) (hU : ∀ v ∈ U, S.lv v = r) :
    ∑ ω, S.Pi ω * Real.exp (2 * ((S.outT ω ∩ U).card : ℝ)) ≤
      Real.exp ((Real.exp 4 - 1) * (1 - S.Δ) ^ S.m * U.card) := by
  have e : ∀ ω, S.outT ω ∩ U =
      (flate S.es S.m (S.words ω r).1 ∩ U) ∪ (flate S.es S.m (S.words ω r).2 ∩ U) := by
    intro ω
    ext v
    rw [mem_inter, mem_union, mem_inter, mem_inter, mem_outT]
    constructor
    · rintro ⟨h, u⟩
      rw [hU v u] at h
      exact h.imp (⟨·, u⟩) (⟨·, u⟩)
    · rintro (⟨h, u⟩ | ⟨h, u⟩)
      · exact ⟨by rw [hU v u]; exact Or.inl h, u⟩
      · exact ⟨by rw [hU v u]; exact Or.inr h, u⟩
  rw [S.sum_block r _ (fun z => Real.exp (2 * (((flate S.es S.m z.1 ∩ U) ∪ (flate S.es S.m z.2 ∩ U)).card : ℝ)))
    fun ω => by simp only [e]]
  set f : S.Word → ℝ := fun w => Real.exp (4 * ((flate S.es S.m w ∩ U).card : ℝ)) with hf
  have split : ∀ z : S.Word × S.Word,
      Real.exp (2 * (((flate S.es S.m z.1 ∩ U) ∪ (flate S.es S.m z.2 ∩ U)).card : ℝ)) ≤
        (f z.1 + f z.2) / 2 := by
    intro z
    have c : (((flate S.es S.m z.1 ∩ U) ∪ (flate S.es S.m z.2 ∩ U)).card : ℝ) ≤
        ((flate S.es S.m z.1 ∩ U).card : ℝ) + ((flate S.es S.m z.2 ∩ U).card : ℝ) := by
      exact_mod_cast card_union_le _ _
    set a : ℝ := 2 * ((flate S.es S.m z.1 ∩ U).card : ℝ) with ha
    set b : ℝ := 2 * ((flate S.es S.m z.2 ∩ U).card : ℝ) with hb
    have fa : f z.1 = Real.exp a * Real.exp a := by
      simp only [hf]; rw [← Real.exp_add]; congr 1; rw [ha]; ring
    have fb : f z.2 = Real.exp b * Real.exp b := by
      simp only [hf]; rw [← Real.exp_add]; congr 1; rw [hb]; ring
    have le : Real.exp (2 * (((flate S.es S.m z.1 ∩ U) ∪ (flate S.es S.m z.2 ∩ U)).card : ℝ)) ≤
        Real.exp a * Real.exp b := by
      rw [← Real.exp_add, Real.exp_le_exp, ha, hb]; linarith
    refine le.trans ?_
    rw [fa, fb]
    nlinarith [sq_nonneg (Real.exp a - Real.exp b)]
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (split z) (S.Pb_nonneg r z)).trans ?_
  have : ∑ z, S.Pb r z * ((f z.1 + f z.2) / 2) =
      (∑ z, S.Pb r z * f z.1 + ∑ z, S.Pb r z * f z.2) / 2 := by
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun z _ => by ring
  rw [this, S.Pb_fst, S.Pb_snd]
  have o : ∑ a, S.Po r a * f a ≤ Real.exp ((Real.exp 4 - 1) * (1 - S.Δ) ^ S.m * U.card) :=
    S.late_block (S.Ko r) (S.Oo r) U
  have ev : ∑ b, S.Pe r b * f b ≤ Real.exp ((Real.exp 4 - 1) * (1 - S.Δ) ^ S.m * U.card) :=
    S.late_block (S.Ke r) (S.Oe r) U
  linarith

/-! ## The interval theorem applies -/

/-- What the forbidden pairs have to satisfy. -/
structure Watched (G : Fin S.N → Fin S.N → (Fin S.N → Letter V) → Finset (Letter V × Letter V)) : Prop where
  G_dep : ∀ i j, Dep (ivl (i.val + 1) j.val) (G i j)
  G_mem : ∀ i j ω h g, (h, g) ∈ G i j ω →
    h ≠ 0 ∧ g ≠ 0 ∧ (S.D G).isE i ∧ (S.D G).isO j ∧ S.blk i < S.blk j
  /-- The watching lemma, the even letter being fixed -/
  watchR : ∀ ω, (S.D G).Possible ω → ∀ i h, h ≠ 0 → ∃ z : V, ∀ j g, (h, g) ∈ G i j ω →
    0 < (S.D G).pL j (Function.update ω j g) → annOf g = some z
  /-- The watching lemma, the odd letter being fixed -/
  watchL : ∀ ω, (S.D G).Possible ω → ∀ j g, g ≠ 0 → ∃ z : V, ∀ i h, (h, g) ∈ G i j ω →
    0 < (S.D G).pR i (Function.update ω i h) → annOf h = some z

theorem good {G : Fin S.N → Fin S.N → (Fin S.N → Letter V) → Finset (Letter V × Letter V)}
    (W : S.Watched G) [Nonempty V] (qb0 : 0 ≤ S.qb) (hΔ : S.Δ ≤ 1 / 1000)
    (small : S.m * S.Δ * (3 * S.qb) ≤ 1 / 1000) : (S.D G).Good := by
  have pL0 : ∀ j ω, 0 ≤ (S.D G).pL j ω := fun j ω =>
    div_nonneg (marg_nonneg _ S.Pi_nonneg _) (marg_nonneg _ S.Pi_nonneg _)
  have pR0 : ∀ i ω, 0 ≤ (S.D G).pR i ω := fun i ω =>
    div_nonneg (marg_nonneg _ S.Pi_nonneg _) (marg_nonneg _ S.Pi_nonneg _)
  have off : ∀ (z : V) r, r ≠ S.lv z → (lf S.F S.lv S.hlv r).q z = 0 := fun z r hr =>
    if_neg fun c => hr c.symm
  refine ⟨S.mono, S.Pi_nonneg, S.Pi_sum, W.G_dep, W.G_mem,
    fun i hi ω _ => (S.sumR_le G i hi ω).trans hΔ, fun j hj ω _ => (S.sumL_le G j hj ω).trans hΔ, ?_, ?_⟩
  · intro ω hω i h hh
    obtain ⟨z, hz⟩ := W.watchR ω hω i h hh
    refine le_of_eq_of_le (S.sum_positions _ Sum.inl (fun p hp => ?_) Sum.inl_injective) ?_
    · refine sum_eq_zero fun g _ => ?_
      split_ifs with c
      swap
      · rfl
      obtain ⟨r, t, e, -⟩ := (W.G_mem _ _ _ _ _ c).2.2.2.1
      exact absurd e (hp r t)
    refine le_trans (sum_le_sum fun r _ => sum_le_sum fun t _ => ?_)
      (le_trans (S.danger_all S.Ko z (fun r hr => off z r hr) (fun r => (S.words ω r).1)
        (fun r => (S.possible_words G hω r).1) qb0) small)
    by_cases et : S.Early t.val
    · exact S.term_le (S.Ko r) z et _ (fun g => (S.D G).pL _ (Function.update ω _ g))
        (fun g : Letter V => (h, g) ∈ G i (S.pos (r, Sum.inl t)) ω) (fun g => S.pL_le G r t ω g) (fun g => pL0 _ _)
        (fun g c => hz _ g c)
    · refine le_of_eq_of_le (sum_eq_zero fun g _ => ?_) ?_
      · rw [if_neg]
        intro c
        obtain ⟨r', t', e, et'⟩ := (W.G_mem _ _ _ _ _ c).2.2.2.1
        have := Sum.inl.inj (Prod.mk.inj (S.pos.injective e)).2
        exact et (this ▸ et')
      · unfold early
        rw [if_neg (show ¬ (t.val ≠ 0 ∧ (t.val - 1) % (S.m + 1) < S.m) from et)]
  · intro ω hω j g hg
    obtain ⟨z, hz⟩ := W.watchL ω hω j g hg
    refine le_of_eq_of_le (S.sum_positions _ Sum.inr (fun p hp => ?_) Sum.inr_injective) ?_
    · refine sum_eq_zero fun h _ => ?_
      split_ifs with c
      swap
      · rfl
      obtain ⟨r, t, e, -⟩ := (W.G_mem _ _ _ _ _ c).2.2.1
      exact absurd e (hp r t)
    refine le_trans (sum_le_sum fun r _ => sum_le_sum fun t _ => ?_)
      (le_trans (S.danger_all S.Ke z (fun r hr => off z r hr) (fun r => (S.words ω r).2)
        (fun r => (S.possible_words G hω r).2.1) qb0) small)
    by_cases et : S.Early t.val
    · exact S.term_le (S.Ke r) z et _ (fun h => (S.D G).pR _ (Function.update ω _ h))
        (fun h : Letter V => (h, g) ∈ G (S.pos (r, Sum.inr t)) j ω) (fun h => S.pR_le G r t ω h) (fun h => pR0 _ _)
        (fun h c => hz _ h c)
    · refine le_of_eq_of_le (sum_eq_zero fun h _ => ?_) ?_
      · rw [if_neg]
        intro c
        obtain ⟨r', t', e, et'⟩ := (W.G_mem _ _ _ _ _ c).2.2.1
        have := Sum.inr.inj (Prod.mk.inj (S.pos.injective e)).2
        exact et (this ▸ et')
      · unfold early
        rw [if_neg (show ¬ (t.val ≠ 0 ∧ (t.val - 1) % (S.m + 1) < S.m) from et)]

end Setup

end Generic

/-! ## The reduction -/

open SimpleGraph RuskeySavage Combined Filter Topology

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))}

/-- The probability `Δ` of an early success. -/
noncomputable def ΔP : ℝ := 1 / 2000

/-- The number `m₀` of early positions of a trial. -/
noncomputable def mP (n : ℕ) : ℕ := ⌈(zetaP n)⁻¹ / ΔP⌉₊

/-- The degrees of the special ends. -/
noncomputable def specS (M : Finset (Sym2 (V n))) (k : V n → ℝ) (x : Sym2 (V n) → ℝ) (v : V n) : ℝ :=
  if v ∈ specialEnds M k then wdeg x v else 0

/-- The cube edges of a set of edges of the augmented forest. -/
noncomputable def realE (A : Finset (Sym2 (V n ⊕ V n))) : Finset (Sym2 (V n)) :=
  univ.filter fun e => Sym2.map Sum.inl e ∈ A

noncomputable def realG (S : Setup (V n ⊕ V n)) (ω : Fin S.N → Letter (V n ⊕ V n)) : Finset (Sym2 (V n)) :=
  realE (S.outG ω)

noncomputable def realT (S : Setup (V n ⊕ V n)) (ω : Fin S.N → Letter (V n ⊕ V n)) : Finset (V n) :=
  univ.filter fun v => Sum.inl v ∈ S.outT ω

lemma map_pair' {α β : Type*} (f : α → β) (a b : α) : Sym2.map f s(a, b) = s(f a, f b) := rfl

lemma mem_realE {A : Finset (Sym2 (V n ⊕ V n))} {e : Sym2 (V n)} :
    e ∈ realE A ↔ Sym2.map Sum.inl e ∈ A := by simp [realE]

/-- The forbidden pairs, with (T4) and (T6) for the resulting law. -/
structure Tests (c C : ℝ) (M : Finset (Sym2 (V n))) (k : V n → ℝ) (Y : Sym2 (V n) → ℝ)
    (BB : Finset (Sym2 (V n))) (S : Setup (V n ⊕ V n)) where
  G : Fin S.N → Fin S.N → (Fin S.N → Letter (V n ⊕ V n)) →
    Finset (Letter (V n ⊕ V n) × Letter (V n ⊕ V n))
  watched : S.Watched G
  cycles : ∀ ω, 0 < (S.D G).law ω → CyclesHit (M ∪ realG S ω) (realT S ω)
  lists : ∀ L ⊆ freeE M, (∀ v, deg L v ≤ 1) → L.Nonempty →
    ∀ y : Sym2 (V n) → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → ∀ z : ℝ, 0 < z →
      ∑ ω, (S.D G).law ω * (if ∑ e ∈ L \ (chords M (realG S ω) (realT S ω) ∩ BB),
            y e * prodEnds (ellOf M (realG S ω) Y) e < (1 - C * zetaP n) * ∑ e ∈ L, y e - z
          then (1 : ℝ) else 0) ≤
        C * Real.exp (-c * qP n ^ 4 * z ^ 2 / L.card)

/-- For the rooted forest `F` of the datum, augmented with its leaves, and the levels
`lv` of the ranks: the certificate families and the orders may be chosen, then the tests. -/
def TestsExist : Prop :=
  ∀ B₀ : ℝ, 0 < B₀ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₁ : ℕ,
    ∀ n ≥ n₁, ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (k : V n → ℝ)
      (x Y : Sym2 (V n) → ℝ) (BB : Finset (Sym2 (V n))), DrawData B₀ M o k x Y BB →
      ∀ F : SForest (V n), F.edges = wsupp x →
        (∀ v, F.q v = if 1 < wdeg x v then wdeg x v - 1 else 0) →
        (∀ v, F.isP v = (decide (IsEvenV v) == true)) →
        (∀ v u, F.par v = some u → F.w v = x s(v, u)) → ParentOK x F.pe →
        (∀ (up down : List (V n)), F.Orders up down → ∀ h : Finset (Sym2 (V n)) → ℝ,
          Dist.ex (F.runAll (trials up down) SForest.init) (fun r => h ((sel r.1).image F.pe)) =
            ∑ T ∈ (wsupp x).powerset, treeW x F.pe T * h T) →
      ∀ (hs : Special F (specS M k x)), (∀ v, (aug F _ hs).q v ≤ zetaP n ^ 2) →
      ∀ (R : ℕ) (lv : V n → Fin R), (∀ u v, lv u < lv v ↔ k u < k v) →
      ∀ (hlv : ∀ v u, (aug F _ hs).par v = some u → Sum.elim lv lv v = Sum.elim lv lv u)
        (h36 : ∀ v, (aug F _ hs).q v ≤ 1 / 36),
      ∃ (Ke : ∀ r, CertFam (lf (aug F _ hs) (Sum.elim lv lv) hlv r) (zetaP n ^ 2))
        (Ko : ∀ r, CertFam (lfo (aug F _ hs) (Sum.elim lv lv) hlv h36 r) (zetaP n ^ 2))
        (up down : List (V n ⊕ V n)) (O : (aug F _ hs).Orders up down) (Δ0 : 0 ≤ ΔP) (Δ1 : ΔP ≤ 1),
        Nonempty (Tests c C M k Y BB
          ⟨aug F _ hs, R, Sum.elim lv lv, hlv, h36, zetaP n ^ 2, Ke, Ko, up, down, O, mP n, ΔP, Δ0, Δ1⟩)

lemma eventually_zeta : ∀ᶠ n : ℕ in atTop, qP n ≤ 1 / 36 ∧ zetaP n ≤ 1 / 4000 := by
  have t : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 100000 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_le_const (show (0 : ℝ) < (1 / 4000) ^ 3 by norm_num), eventually_ge_atTop 1]
    with n h h1
  have q := (qP_bounds h1).1.trans h
  refine ⟨q.trans (by norm_num), ?_⟩
  unfold zetaP
  refine (Real.rpow_le_rpow (qP_pos n).le q (by norm_num)).trans (le_of_eq ?_)
  have := Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 1 / 4000 by norm_num) (show (3 : ℕ) ≠ 0 by norm_num)
  simpa only [Nat.cast_ofNat, one_div] using this

/-- The selection of the augmented forest, restricted to the cube, has the law of the reading of `F`. -/
lemma law_real (F : SForest (V n)) (s : V n → ℝ) (hs : Special F s) (S : Setup (V n ⊕ V n))
    (hS : S.F = aug F s hs) {up down : List (V n)} (O : F.Orders up down) (g : Finset (Sym2 (V n)) → ℝ) :
    ∑ ω, S.Pi ω * g (realG S ω) =
      Dist.ex (F.runAll (trials up down) SForest.init) (fun r => g ((sel r.1).image F.pe)) := by
  have O' : (aug F s hs).Orders S.up S.down := hS ▸ S.O
  have a := S.law_outG fun A => g (realE A)
  change ∑ ω, S.Pi ω * g (realG S ω) = _ at a
  rw [a, hS, (aug F s hs).ex_sel O' fun A => g (realE A),
    aug_sum F s hs fun T' => g (realE (T'.image (aug F s hs).pe)), F.ex_sel O]
  refine sum_congr rfl fun T hT => ?_
  have e : realE ((T.image Sum.inl ∪ Phi F s).image (aug F s hs).pe) = T.image F.pe := by
    ext e
    rw [mem_realE, mem_image, mem_image]
    have real : ∀ j ∈ T, (aug F s hs).pe (.inl j) = Sym2.map Sum.inl (F.pe j) := by
      intro j hj
      have p := F.mem_nonroot.1 (mem_powerset.1 hT hj)
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 p
      have pa : (aug F s hs).par (.inl j) = some (.inl u) := (Aug.par_inl_eq F s).2 hu
      rw [(aug F s hs).pe_of pa, F.pe_of hu, map_pair']
    have fict : ∀ y ∈ Phi F s, (aug F s hs).pe y ≠ Sym2.map Sum.inl e := by
      intro y hy c
      have inr : ∀ v : V n, (.inr v : V n ⊕ V n) ∉ Sym2.map Sum.inl e := by
        intro v m
        obtain ⟨a, -, h⟩ := Sym2.mem_map.1 m
        exact Sum.inl_ne_inr h
      rcases y with v | v
      · have h := (mem_Phi_inl F s v).1 hy
        have pa : (aug F s hs).par (.inl v) = some (.inr v) := (Aug.par_inl_inr F s).2 ⟨rfl, h⟩
        rw [(aug F s hs).pe_of pa] at c
        exact inr v (c ▸ Sym2.mem_mk_right _ _)
      · refine inr v (c ▸ ?_)
        unfold SForest.pe
        exact Sym2.mem_mk_left _ _
    constructor
    · rintro ⟨y, hy, h⟩
      rcases mem_union.1 hy with m | m
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 m
        rw [real j hj] at h
        exact ⟨j, hj, Sym2.map.injective Sum.inl_injective h⟩
      · exact absurd h (fict y m)
    · rintro ⟨j, hj, rfl⟩
      exact ⟨.inl j, mem_union_left _ (mem_image_of_mem _ hj), real j hj⟩
  rw [e]

set_option maxHeartbeats 4000000 in
attribute [local irreducible] mP in
theorem readingsCoreExist_of_tests (H : TestsExist) : ReadingsCoreExist := by
  intro B₀ hB
  obtain ⟨c, C, hc, hC, n₁, h⟩ := H B₀ hB
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 eventually_zeta
  have K0 : (0 : ℝ) < Real.exp 4 - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by norm_num))
  refine ⟨c, C, Real.exp 4 - 1, hc, hC, K0, max n₁ n₂, fun n hn M o k x Y BB hD => ?_⟩
  classical
  obtain ⟨small, zsmall⟩ := h2 n (le_trans (le_max_right _ _) hn)
  obtain ⟨F, par, pok, Fe, Fpe, Fq, FP, Fw, Fdeg, law⟩ := reading_of_datum hD small true
  subst Fpe
  have q0 := qP_pos n
  have z0 : 0 < zetaP n := Real.rpow_pos_of_pos q0 _
  have qq : ∀ v, F.q v ≤ qP n := by
    intro v
    rw [Fq v]
    split_ifs with c1
    · have : v ∈ holes M := by
        by_contra c2
        exact absurd (hD.x_covered v c2) (not_le.2 c1)
      have := hD.x_hole v this
      linarith
    · exact q0.le
  have qz : qP n ≤ zetaP n ^ 2 := by
    have e : zetaP n ^ 2 = qP n ^ (2 / 3 : ℝ) := by
      unfold zetaP
      rw [← Real.rpow_natCast (qP n ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul q0.le]
      norm_num
    rw [e]
    conv_lhs => rw [← Real.rpow_one (qP n)]
    exact Real.rpow_le_rpow_of_exponent_ge q0 (small.trans (by norm_num)) (by norm_num)
  -- the edges of `F`
  have pe_mem : ∀ j, F.par j ≠ none → F.pe j ∈ wsupp x := fun j p => by
    rw [← Fe]
    exact mem_image_of_mem _ (F.mem_nonroot.2 p)
  have xlow : ∀ e ∈ wsupp x, qP n ≤ x e := by
    intro e he
    obtain ⟨j, hj⟩ := hD.x_grid e
    have ne : x e ≠ 0 := mem_wsupp.1 he
    have j1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with z | z
      · rw [z, Nat.cast_zero, zero_mul] at hj
        exact absurd hj ne
      · exact z
    rw [hj]
    exact le_mul_of_one_le_left q0.le (by exact_mod_cast j1)
  have wpos : ∀ j u, F.par j = some u → qP n ≤ F.w j := by
    intro j u p
    rw [Fw j u p, ← F.pe_of p]
    exact xlow _ (pe_mem j (by rw [p]; simp))
  -- the special ends
  have sdeg : ∀ z : V n, 0 ≤ wdeg x z := by
    intro z
    rw [← Fdeg z]
    have h1 : 0 ≤ F.w z := F.w_nonneg z
    have h2 : 0 ≤ F.mass z := sum_nonneg fun i _ => F.w_nonneg i
    linarith
  have scov : ∀ v ∈ specialEnds M k, deg M v = 1 := by
    intro v hv
    refine le_antisymm (hD.maximal.1.2 v) (card_pos.2 ?_)
    obtain ⟨-, a, b, ab, -, -, -, e⟩ := mem_filter.1 hv
    refine ⟨s(a, b), mem_filter.2 ⟨ab, ?_⟩⟩
    rcases e with rfl | rfl
    exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
  have snotq : ∀ v ∈ specialEnds M k, F.q v = 0 := by
    intro v hv
    have : v ∉ holes M := fun c' => by
      have m0 : deg M v = 0 := (mem_filter.1 c').2
      rw [scov v hv] at m0
      exact one_ne_zero m0
    rw [Fq v, if_neg (not_lt.2 (hD.x_covered v this))]
  have spos : ∀ v, 0 < specS M k x v → v ∈ specialEnds M k := by
    intro v h'
    by_contra c'
    unfold specS at h'
    rw [if_neg c'] at h'
    exact lt_irrefl _ h'
  have seq : ∀ v ∈ specialEnds M k, specS M k x v = wdeg x v := fun v hv => if_pos hv
  have sle : ∀ v, specS M k x v ≤ qP n := by
    intro v
    unfold specS
    split_ifs with c'
    exacts [hD.x_special v c', q0.le]
  have hs : Special F (specS M k x) := by
    refine ⟨fun v => ?_, fun v h' => snotq v (spos v h'), fun v => (sle v).trans small,
      fun v h' => by rw [seq v (spos v h')]; exact Fdeg v, fun v h' p => ?_⟩
    · unfold specS
      split_ifs
      exacts [sdeg v, le_rfl]
    · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 p
      refine le_antisymm ?_ ?_
      · rw [seq v (spos v h'), ← Fdeg v]
        exact le_add_of_nonneg_right (sum_nonneg fun i _ => F.w_nonneg i)
      · exact (sle v).trans (wpos v u hu)
  -- a special end with a parent has no child
  have nokid : ∀ t, 0 < specS M k x t → F.par t ≠ none → ∀ j, F.par j ≠ some t := by
    intro t st p j pj
    have e1 := hs.deg t st
    have e2 := hs.par t st p
    have m0 : F.mass t = 0 := by linarith
    have := F.w_le_mass pj
    have := wpos j t pj
    linarith
  set F' := aug F (specS M k x) hs with hF'
  have aq : ∀ v, F'.q v ≤ qP n := by
    intro v
    rcases v with v | v
    · change (if 0 < specS M k x v then specS M k x v else F.q v) ≤ _
      split_ifs
      exacts [sle v, qq v]
    · exact q0.le
  have h36 : ∀ v, F'.q v ≤ 1 / 36 := fun v => (aq v).trans small
  -- the levels
  set I : Finset ℝ := univ.image k with hI
  have kI : ∀ v, k v ∈ I := fun v => mem_image_of_mem _ (mem_univ v)
  set e := I.orderIsoOfFin rfl with he
  set lv : V n → Fin I.card := fun v => e.symm ⟨k v, kI v⟩ with hlvdef
  have lvlt : ∀ u v, lv u < lv v ↔ k u < k v := by
    intro u v
    exact e.symm.lt_iff_lt
  have edge : ∀ u v, s(u, v) ∈ wsupp x → lv u = lv v := by
    intro u v h'
    simp only [hlvdef]
    exact congrArg _ (Subtype.ext (hD.x_rank u v h'))
  have Flv : ∀ v u, F.par v = some u → lv v = lv u := by
    intro v u p
    refine edge v u ?_
    rw [← F.pe_of p]
    exact pe_mem v (by rw [p]; simp)
  set lvA : V n ⊕ V n → Fin I.card := Sum.elim lv lv with hlvA
  have hlv : ∀ v u, F'.par v = some u → lvA v = lvA u := by
    intro v u p
    rcases v with v | v
    · rcases u with u | u
      · exact Flv v u ((Aug.par_inl_eq F _).1 p)
      · obtain ⟨rfl, -⟩ := (Aug.par_inl_inr F _).1 p
        rfl
    · obtain ⟨rfl, -⟩ := (Aug.par_inr F _).1 p
      rfl
  have Δ0 : (0 : ℝ) ≤ ΔP := by unfold ΔP; norm_num
  have Δ1 : ΔP ≤ 1 := by unfold ΔP; norm_num
  obtain ⟨Ke, Ko, up, down, O, Δ0', Δ1', ⟨T⟩⟩ := h n (le_trans (le_max_left _ _) hn) M o k x Y BB hD F Fe
    Fq FP Fw pok law hs (fun v => (aq v).trans qz) I.card lv lvlt hlv h36
  set S : Setup (V n ⊕ V n) :=
    ⟨F', I.card, lvA, hlv, h36, zetaP n ^ 2, Ke, Ko, up, down, O, mP n, ΔP, Δ0', Δ1'⟩ with hS
  -- the numbers
  have mlow : (zetaP n)⁻¹ ≤ (mP n : ℝ) * ΔP := by
    have := Nat.le_ceil ((zetaP n)⁻¹ / ΔP)
    rw [div_le_iff₀ (show (0 : ℝ) < ΔP by unfold ΔP; norm_num)] at this
    unfold mP
    exact this
  have mhigh : (mP n : ℝ) * ΔP ≤ (zetaP n)⁻¹ + ΔP := by
    have d : (0 : ℝ) < ΔP := by unfold ΔP; norm_num
    have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (zetaP n)⁻¹ / ΔP by positivity)).le
    have := mul_le_mul_of_nonneg_right this d.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ d.ne'] at this
    unfold mP
    exact this
  have dsmall : (mP n : ℝ) * ΔP * (3 * zetaP n ^ 2) ≤ 1 / 1000 := by
    refine (mul_le_mul_of_nonneg_right mhigh (by positivity)).trans ?_
    have e1 : ((zetaP n)⁻¹ + ΔP) * (3 * zetaP n ^ 2) = 3 * zetaP n + 3 * ΔP * zetaP n ^ 2 := by
      field_simp
    rw [e1]
    have : zetaP n ^ 2 ≤ zetaP n := by nlinarith
    unfold ΔP
    nlinarith
  have rho : (1 - ΔP) ^ mP n ≤ lateP n := by
    have d1 : 1 - ΔP ≤ Real.exp (-ΔP) := by
      have := Real.add_one_le_exp (-ΔP); linarith
    refine (pow_le_pow_left₀ (by linarith) d1 _).trans ?_
    rw [← Real.exp_nat_mul]
    unfold lateP
    rw [Real.exp_le_exp]
    linarith
  have Vne : Nonempty (V n ⊕ V n) := ⟨.inl fun _ => false⟩
  have good : (S.D T.G).Good :=
    S.good T.watched (by change (0 : ℝ) ≤ zetaP n ^ 2; positivity)
      (by change ΔP ≤ 1 / 1000; unfold ΔP; norm_num) dsmall
  -- the state of a possible configuration
  have pe_edge : ∀ (ω) (e' : Sym2 (V n ⊕ V n)) (v : V n ⊕ V n), v ∈ e' → e' ∈ S.outG ω →
      ∃ j, j ∈ S.sl (S.words ω (lvA v)).1 ∧ F'.par j ≠ none ∧ F'.pe j = e' := by
    intro ω e' v hv he'
    obtain ⟨j, hj, rfl⟩ := mem_image.1 he'
    obtain ⟨h1, p⟩ := (S.mem_selv ω j).1 hj
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 p
    have : lvA v = lvA j := by
      rw [show S.F.pe j = s(j, u) from F'.pe_of hu] at hv
      rcases Sym2.mem_iff.1 hv with c' | c'
      · rw [c']
      · rw [c']; exact (hlv j u hu).symm
    refine ⟨j, ?_, p, rfl⟩
    rw [this]; exact h1
  have dep_out : ∀ (v : V n ⊕ V n) ω ω', S.words ω (lvA v) = S.words ω' (lvA v) →
      ∀ e' : Sym2 (V n ⊕ V n), v ∈ e' → (e' ∈ S.outG ω ↔ e' ∈ S.outG ω') := by
    have one : ∀ (v : V n ⊕ V n) ω ω', S.words ω (lvA v) = S.words ω' (lvA v) →
        ∀ e' : Sym2 (V n ⊕ V n), v ∈ e' → e' ∈ S.outG ω → e' ∈ S.outG ω' := by
      intro v ω ω' w e' hv he'
      obtain ⟨j, hj, p, rfl⟩ := pe_edge ω e' v hv he'
      refine mem_image.2 ⟨j, (S.mem_selv ω' j).2 ⟨?_, p⟩, rfl⟩
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 p
      have l : lvA j = lvA v := by
        rw [F'.pe_of hu] at hv
        rcases Sym2.mem_iff.1 hv with c' | c'
        · rw [c']
        · rw [c']; exact hlv j u hu
      change j ∈ S.sl (S.words ω' (lvA j)).1
      rw [l, ← w]; exact hj
    exact fun v ω ω' w e' hv => ⟨one v ω ω' w e' hv, one v ω' ω w.symm e' hv⟩
  -- the edges of a double of the augmented forest
  have dbl : ∀ ω, (S.D T.G).Possible ω → ∀ t, Sum.inl t ∈ S.outT ω →
      0 < F'.q (.inl t) ∧ ∃ d, F'.par d = some (.inl t) ∧ F'.par (.inl t) ≠ none ∧
        (S.outG ω).filter (fun e' => (.inl t : V n ⊕ V n) ∈ e') = {F'.pe (.inl t), F'.pe d} ∧
        F'.pe (.inl t) ≠ F'.pe d := by
    intro ω hω t ht
    set t' : V n ⊕ V n := .inl t with ht'
    have w := S.possible_words T.G hω (lvA t')
    have key : ∀ (G : SForest (V n ⊕ V n)) (K : CertFam G (zetaP n ^ 2)),
        (∀ j u, G.par j = some u → F'.par j = some u) →
        (∀ j u, F'.par j = some u → lvA j = lvA t' → G.par j = some u) → G.q t' ≤ F'.q t' →
        ∀ c P C, 0 < (K.G c).hw P C → (K.G c).takenSet P C = S.sl (S.words ω (lvA t')).1 →
          t' ∈ (K.G c).dblSet P C → 0 < F'.q t' ∧ ∃ d, F'.par d = some t' ∧ F'.par t' ≠ none ∧
            (S.outG ω).filter (fun e' => t' ∈ e') = {F'.pe t', F'.pe d} ∧ F'.pe t' ≠ F'.pe d := by
      intro G K sub sup qle c P C hw ts hd
      obtain ⟨qt, -, tt, d, pd, td, only⟩ := Setup.double_edges K c P C hw hd
      have Fd : F'.par d = some t' := sub d t' pd
      have ld : lvA d = lvA t' := hlv d t' Fd
      have pt : F'.par t' ≠ none := fun c' => (lt_of_lt_of_le qt qle).ne' (F'.root t' c').2
      refine ⟨lt_of_lt_of_le qt qle, d, Fd, pt, ?_⟩
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 pt
      have tsel : t' ∈ S.selv ω := (S.mem_selv ω t').2 ⟨by rw [ts] at tt; exact tt, pt⟩
      have dsel : d ∈ S.selv ω := by
        refine (S.mem_selv ω d).2 ⟨?_, by change F'.par d ≠ none; rw [Fd]; simp⟩
        change d ∈ S.sl (S.words ω (lvA d)).1
        rw [ld, ← ts]; exact td
      have ne : F'.pe t' ≠ F'.pe d := by
        intro q'
        have := F'.pe_inj pt (by rw [Fd]; simp) q'
        have dep := F'.depth_par d t' Fd
        rw [← this] at dep
        omega
      refine ⟨?_, ne⟩
      ext e'
      rw [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨he', tm⟩
        obtain ⟨j, hj, p, rfl⟩ := pe_edge ω e' t' tm he'
        obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.1 p
        rw [F'.pe_of hu'] at tm
        rcases Sym2.mem_iff.1 tm with c' | c'
        · exact Or.inl (by rw [c'])
        · rw [← c'] at hu'
          have lj : lvA j = lvA t' := hlv j t' hu'
          have : j = d := only j (sup j t' hu' lj) (by rw [ts]; exact hj)
          exact Or.inr (by rw [this])
      · rintro (rfl | rfl)
        · exact ⟨mem_image_of_mem _ tsel, by rw [F'.pe_of hu]; exact Sym2.mem_mk_left _ _⟩
        · exact ⟨mem_image_of_mem _ dsel, by rw [F'.pe_of Fd]; exact Sym2.mem_mk_right _ _⟩
    have sub : ∀ j u, (lf F' lvA hlv (lvA t')).par j = some u → F'.par j = some u := by
      intro j u h'
      change (if lvA j = lvA t' then F'.par j else none) = some u at h'
      split_ifs at h'
      exact h'
    have sup : ∀ j u, F'.par j = some u → lvA j = lvA t' → (lf F' lvA hlv (lvA t')).par j = some u := by
      intro j u h' l
      change (if lvA j = lvA t' then F'.par j else none) = some u
      rw [if_pos l, h']
    have qle : (lf F' lvA hlv (lvA t')).q t' ≤ F'.q t' := by
      change (if lvA t' = lvA t' then F'.q t' else 0) ≤ _
      rw [if_pos rfl]
    rcases (S.mem_outT ω t').1 ht with m | m
    · obtain ⟨c', P, C, hw, ts, hd⟩ := S.late_odd w.1 m
      exact key _ (Ko (lvA t')) sub sup qle c' P C hw ts hd
    · obtain ⟨c', P, C, hw, ts, hd⟩ := S.late_even w.2.1 m
      exact key _ (Ke (lvA t')) sub sup qle c' P C hw (ts.trans w.2.2.symm) hd
  have poss : ∀ ω, (S.D T.G).Possible ω → ∀ t ∈ realT S ω,
      t ∈ holes M ∪ specialEnds M k ∧ deg (M ∪ realG S ω) t = 2 ∧ 0 < deg (realG S ω) t := by
    intro ω hω t ht
    have ht' : Sum.inl t ∈ S.outT ω := (mem_filter.1 ht).2
    obtain ⟨q, d, Fd, pt, eq, ne⟩ := dbl ω hω t ht'
    have sub : realG S ω ⊆ freeE M := by
      intro e' he'
      have m := mem_realE.1 he'
      induction e' using Sym2.ind with
      | _ a b =>
        obtain ⟨j, -, p, ej⟩ := pe_edge ω _ (.inl a) (by rw [map_pair']; exact Sym2.mem_mk_left _ _) m
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 p
        rw [F'.pe_of hu, map_pair'] at ej
        refine supp_free hD ?_
        have : ∀ j0 u0, F'.par (.inl j0) = some (.inl u0) → s(j0, u0) ∈ wsupp x := by
          intro j0 u0 p0
          have p1 := (Aug.par_inl_eq F _).1 p0
          rw [← F.pe_of p1]
          exact pe_mem j0 (by rw [p1]; simp)
        rcases Sym2.eq_iff.1 ej with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2] at hu
          exact this a b hu
        · rw [e1, e2] at hu
          rw [Sym2.eq_swap]
          exact this b a hu
    -- the real edges at `t`, and the edge to the leaf
    have split : (S.outG ω).filter (fun e' => (.inl t : V n ⊕ V n) ∈ e') =
        ((realG S ω).filter fun e' => t ∈ e').image (Sym2.map Sum.inl) ∪
          ((S.outG ω).filter fun e' => e' = s(.inl t, .inr t)) := by
      ext e'
      simp only [mem_union, mem_filter, mem_image]
      constructor
      · rintro ⟨he', tm⟩
        obtain ⟨j, -, p, rfl⟩ := pe_edge ω e' _ tm he'
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 p
        rw [F'.pe_of hu] at tm he' ⊢
        rcases j with j | j
        · rcases u with u | u
          · refine Or.inl ⟨s(j, u), ⟨mem_realE.2 (by rwa [map_pair']), ?_⟩, map_pair' _ _ _⟩
            rcases Sym2.mem_iff.1 tm with c' | c'
            · rw [Sum.inl_injective c']; exact Sym2.mem_mk_left _ _
            · rw [Sum.inl_injective c']; exact Sym2.mem_mk_right _ _
          · obtain ⟨rfl, -⟩ := (Aug.par_inl_inr F _).1 hu
            rcases Sym2.mem_iff.1 tm with c' | c'
            · obtain rfl := Sum.inl_injective c'
              exact Or.inr ⟨he', rfl⟩
            · exact absurd c' Sum.inl_ne_inr
        · obtain ⟨rfl, -⟩ := (Aug.par_inr F _).1 hu
          rcases Sym2.mem_iff.1 tm with c' | c'
          · exact absurd c' Sum.inl_ne_inr
          · obtain rfl := Sum.inl_injective c'
            have sw : s((Sum.inr t : V n ⊕ V n), Sum.inl t) = s(Sum.inl t, Sum.inr t) := Sym2.eq_swap
            exact Or.inr ⟨he', sw⟩
      · rintro (⟨e0, ⟨m, tm⟩, rfl⟩ | ⟨he', rfl⟩)
        · exact ⟨mem_realE.1 m, Sym2.mem_map.2 ⟨t, tm, rfl⟩⟩
        · exact ⟨he', Sym2.mem_mk_left _ _⟩
    have card2 : ((S.outG ω).filter (fun e' => (.inl t : V n ⊕ V n) ∈ e')).card = 2 := by
      rw [eq, card_pair ne]
    have disj : Disjoint (((realG S ω).filter fun e' => t ∈ e').image (Sym2.map Sum.inl))
        ((S.outG ω).filter fun e' => e' = s(.inl t, .inr t)) := by
      rw [Finset.disjoint_left]
      intro e' h1 h2
      obtain ⟨e0, -, rfl⟩ := mem_image.1 h1
      have : (.inr t : V n ⊕ V n) ∈ Sym2.map Sum.inl e0 := by
        rw [(mem_filter.1 h2).2]; exact Sym2.mem_mk_right _ _
      obtain ⟨a, -, h'⟩ := Sym2.mem_map.1 this
      exact Sum.inl_ne_inr h'
    have sum2 : deg (realG S ω) t + ((S.outG ω).filter fun e' => e' = s(.inl t, .inr t)).card = 2 := by
      rw [← card2, split, card_union_of_disjoint disj,
        card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)]
      rfl
    have leaf1 : ((S.outG ω).filter fun e' => e' = s(.inl t, .inr t)).card ≤ 1 :=
      card_le_one.2 fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
    have MG : deg (M ∪ realG S ω) t = deg M t + deg (realG S ω) t := by
      unfold deg
      rw [filter_union, card_union_of_disjoint]
      exact (Finset.disjoint_of_subset_right sub
        (Finset.disjoint_left.2 fun a ha hb => (mem_freeE.1 hb).2 ha)).mono (filter_subset _ _) (filter_subset _ _)
    by_cases st : 0 < specS M k x t
    · have sp := spos t st
      have m1 := scov t sp
      have one : ((S.outG ω).filter fun e' => e' = s(.inl t, .inr t)).card = 1 := by
        refine le_antisymm leaf1 (card_pos.2 ?_)
        have mem : s(.inl t, .inr t) ∈ (S.outG ω).filter (fun e' => (.inl t : V n ⊕ V n) ∈ e') := by
          rw [eq, mem_insert, mem_singleton]
          by_cases p : F.par t = none
          · left
            have pa : F'.par (.inl t) = some (.inr t) := (Aug.par_inl_inr F _).2 ⟨rfl, st, p⟩
            rw [F'.pe_of pa]
          · right
            have pd : d = .inr t := by
              rcases d with j | j
              · exact absurd ((Aug.par_inl_eq F _).1 Fd) (nokid t st p j)
              · have := ((Aug.par_inr F _).1 Fd).1
                rw [Sum.inl_injective this]
            have pa : F'.par (.inr t) = some (.inl t) := (Aug.par_inr F _).2 ⟨rfl, st, p⟩
            rw [pd, F'.pe_of pa, Sym2.eq_swap]
        exact ⟨_, mem_filter.2 ⟨(mem_filter.1 mem).1, rfl⟩⟩
      exact ⟨mem_union_right _ sp, by omega, by omega⟩
    · have Fqt : 0 < F.q t := by
        change 0 < (if 0 < specS M k x t then specS M k x t else F.q t) at q
        rwa [if_neg st] at q
      have hole : t ∈ holes M := by
        by_contra c'
        have := hD.x_covered t c'
        rw [Fq t, if_neg (not_lt.2 this)] at Fqt
        exact lt_irrefl _ Fqt
      have m0 : deg M t = 0 := (mem_filter.1 hole).2
      have zero : ((S.outG ω).filter fun e' => e' = s(.inl t, .inr t)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro e' he' c'
        obtain ⟨j, -, p, ej⟩ := pe_edge ω e' (.inr t) (by rw [c']; exact Sym2.mem_mk_right _ _) he'
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 p
        rw [F'.pe_of hu, c'] at ej
        rcases Sym2.eq_iff.1 ej with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2] at hu
          exact st ((Aug.par_inl_inr F _).1 hu).2.1
        · rw [e1, e2] at hu
          exact st ((Aug.par_inr F _).1 hu).2.1
      exact ⟨mem_union_left _ hole, by omega, by omega⟩
  have dep_real : ∀ (v : V n) ω ω', S.words ω (lvA (.inl v)) = S.words ω' (lvA (.inl v)) →
      ∀ e' : Sym2 (V n), v ∈ e' → (e' ∈ realG S ω ↔ e' ∈ realG S ω') := by
    intro v ω ω' w e' hv
    rw [realG, realG, mem_realE, mem_realE]
    exact dep_out (.inl v) ω ω' w _ (Sym2.mem_map.2 ⟨v, hv, rfl⟩)
  obtain ⟨upF, downF, OF⟩ := F.orders_exist
  refine ⟨{
    N := S.N, A := Letter (V n ⊕ V n), fin := inferInstance, dec := inferInstance, zero := inferInstance
    D := S.D T.G, good := good, out := fun ω => (realG S ω, realT S ω), lv := fun v => (lv v).val
    lv_mem := fun v => mem_image.2 ⟨S.pos (lv v, Sum.inl ⟨0, S.H_pos⟩), mem_univ _, S.blk_pos _ _⟩
    lv_edge := fun u v h' => congrArg Fin.val (edge u v h')
    dep_deg := ?_, dep_late := ?_, dep_edge := ?_
    par := F.pe, par_ok := pok
    sel := fun g => (law_real F _ hs S rfl OF g).trans (law _ _ OF g)
    late_pos := ?_, late := ?_, late_marg := ?_, late_mgf := ?_
    cycles := T.cycles, lists := T.lists }⟩
  · intro v ω ω' a
    have w := S.words_agree (r := lv v) a
    refine congrArg Finset.card (Finset.ext fun e' => ?_)
    rw [mem_filter, mem_filter]
    exact and_congr_left fun hv => dep_real v ω ω' w e' hv
  · intro v ω ω' a
    have w := S.words_agree (r := lv v) a
    change (v ∈ realT S ω) = (v ∈ realT S ω')
    have e1 := S.mem_outT ω (.inl v)
    have e2 := S.mem_outT ω' (.inl v)
    change _ ↔ Sum.inl v ∈ flate S.es S.m (S.words ω (lv v)).1 ∨
      Sum.inl v ∈ flate S.es S.m (S.words ω (lv v)).2 at e1
    change _ ↔ Sum.inl v ∈ flate S.es S.m (S.words ω' (lv v)).1 ∨
      Sum.inl v ∈ flate S.es S.m (S.words ω' (lv v)).2 at e2
    unfold realT
    rw [mem_filter, mem_filter, e1, e2, w]
  · intro e'
    induction e' using Sym2.ind with
    | _ a b =>
      refine ⟨(lv a).val, mem_image.2 ⟨S.pos (lv a, Sum.inl ⟨0, S.H_pos⟩), mem_univ _, S.blk_pos _ _⟩,
        fun ω ω' ag => ?_⟩
      exact propext (dep_real a ω ω' (S.words_agree (r := lv a) ag) _ (Sym2.mem_mk_left _ _))
  · intro ω hω t ht
    exact (poss ω hω t ht).1
  · intro ω hω t ht
    exact (poss ω hω t ht).2
  · intro v
    change ∑ ω, S.Pi ω * (if v ∈ realT S ω then (1 : ℝ) else 0) ≤ lateP n
    have e1 : ∀ ω, v ∈ realT S ω ↔ (.inl v : V n ⊕ V n) ∈ S.outT ω := fun ω => by simp [realT]
    simp only [e1]
    refine (S.sum_late_one (.inl v) ?_).trans rho
    change F.isP v = true ∨ (!F.isP v) = true
    cases F.isP v <;> simp
  · intro U r
    change ∑ ω, S.Pi ω * Real.exp (2 * ((realT S ω ∩ U.filter (fun v => (lv v).val = r)).card : ℝ)) ≤
      Real.exp ((Real.exp 4 - 1) * (U.filter (fun v => (lv v).val = r)).card * lateP n)
    set U' := U.filter (fun v => (lv v).val = r) with hU'
    set U'' : Finset (V n ⊕ V n) := U'.image Sum.inl with hU''
    have cardU : U''.card = U'.card := card_image_of_injective _ Sum.inl_injective
    have cardI : ∀ ω, (S.outT ω ∩ U'').card = (realT S ω ∩ U').card := by
      intro ω
      have : S.outT ω ∩ U'' = (realT S ω ∩ U').image Sum.inl := by
        ext z
        simp only [hU'', mem_inter, mem_image, realT, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, a, ha, rfl⟩
          exact ⟨a, ⟨h1, ha⟩, rfl⟩
        · rintro ⟨a, ⟨h1, ha⟩, rfl⟩
          exact ⟨h1, a, ha, rfl⟩
      rw [this, card_image_of_injective _ Sum.inl_injective]
    simp only [← cardI, ← cardU]
    by_cases rr : r < I.card
    · refine (S.sum_late_exp ⟨r, rr⟩ U'' fun z hz => ?_).trans (Real.exp_le_exp.2 ?_)
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
        exact Fin.ext (mem_filter.1 hv).2
      · rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left rho (mul_nonneg K0.le (Nat.cast_nonneg _))
    · have e0 : U'' = ∅ := by
        have : U' = ∅ := filter_false_of_mem fun v _ c' => rr (c' ▸ (lv v).isLt)
        rw [hU'', this, image_empty]
      rw [e0]
      simp only [inter_empty, card_empty, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
      exact S.Pi_sum.le

/-- **Reduction of `InterfaceT`** to the tests. -/
theorem interfaceT_of_tests (H : TestsExist) : InterfaceT :=
  interfaceT_of_core (readingsCoreExist_of_tests H)

end Combined.Draw
