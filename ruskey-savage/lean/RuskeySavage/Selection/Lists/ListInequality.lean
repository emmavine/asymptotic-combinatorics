module

public import RuskeySavage.Selection.Lists.OneWord
public import RuskeySavage.Selection.Lists.ExponentialMoments
public import RuskeySavage.Selection.Lists.Payment

@[expose] public section

/-!
# The list proposition: the list inequality for the interval law

For a datum with its draw (`Inst`), certificate families satisfying the certificate lemma (`CertJoint`) and the
parameters of the proof:

`P (∑_{e ∈ L \ (J ∩ B)} y e * ell u * ell v < (1 - 50 ζ) ∑ y - z) ≤ 6 exp (- q^4 z^2 / (23328 |L|))`.

Each edge `e` is oriented once (`Oriented`): `aa e` is read first and `bb e`, whose certificate is read, is in
a level not before. Four events are excluded:

* `equal_tail`: the edges with both ends in the same level;
* `first_tail`: `T1 = ∑ y * ell (aa) * theta (bb)`, the second end replaced by the mean of its minorant;
* `cert_tail` (one per direction): the certificates, with weights read before the level of `bb`;
* `pay_tail` (one per direction): the successful tests, with predictable weights.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SimpleGraph RuskeySavage Combined SForest

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))}

/-! ## The orientation of the edges -/

noncomputable def ori (M : Finset (Sym2 (V n))) (k : V n → ℝ) (e : Sym2 (V n)) : V n × V n × Bool :=
  Classical.epsilon fun p => e = s(p.1, p.2.1) ∧ Oriented M k p.1 p.2.1 p.2.2

/-- The side of the edge: `true` for the even words (ranks read downwards). -/
noncomputable def dir (M : Finset (Sym2 (V n))) (k : V n → ℝ) (e : Sym2 (V n)) : Bool := (ori M k e).2.2

/-- The end whose certificate is read. -/
noncomputable def bb (M : Finset (Sym2 (V n))) (k : V n → ℝ) (e : Sym2 (V n)) : V n := (ori M k e).1

/-- The end read first. -/
noncomputable def aa (M : Finset (Sym2 (V n))) (k : V n → ℝ) (e : Sym2 (V n)) : V n := (ori M k e).2.1

/-- The level `q` is read strictly before the level `r`. -/
def Before (s : Bool) (q r : ℕ) : Prop := cond s (r < q) (q < r)

instance (s : Bool) (q r : ℕ) : Decidable (Before s q r) := by
  unfold Before; cases s <;> infer_instance

namespace Inst

variable (I : Inst B₀ M o k x Y BB)

include I in
lemma ori_spec {e : Sym2 (V n)} (he : e ∈ freeE M) :
    e = s(bb M k e, aa M k e) ∧ Oriented M k (bb M k e) (aa M k e) (dir M k e) := by
  have h : ∃ p : V n × V n × Bool, e = s(p.1, p.2.1) ∧ Oriented M k p.1 p.2.1 p.2.2 := by
    obtain ⟨u, v, s, h⟩ := exists_oriented I he
    exact ⟨(u, v, s), h⟩
  exact Classical.epsilon_spec h

noncomputable def la (e : Sym2 (V n)) : Fin I.S.R := I.S.lv (.inl (aa M k e))

noncomputable def lb (e : Sym2 (V n)) : Fin I.S.R := I.S.lv (.inl (bb M k e))

lemma la_lb {e : Sym2 (V n)} (he : e ∈ freeE M) (ne : I.la e ≠ I.lb e) :
    Before (dir M k e) (I.la e).val (I.lb e).val := by
  obtain ⟨eq, or⟩ := I.ori_spec he
  have lv_le : ∀ u v : V n, k v ≤ k u → I.S.lv (.inl v) ≤ I.S.lv (.inl u) := fun u v h =>
    not_lt.1 fun c => not_le.2 ((I.lvlt u v).1 c) h
  unfold Before
  cases h : dir M k e
  · have eu : IsEvenV (bb M k e) := or.hu.2 h
    have ov : ¬ IsEvenV (aa M k e) := fun c => by
      have := or.hv.1 c
      rw [h] at this
      exact Bool.noConfusion this
    have le : I.la e ≤ I.lb e := lv_le _ _ (I.hD.order _ _ (eq ▸ he) eu ov)
    exact Fin.lt_def.1 (lt_of_le_of_ne le ne)
  · have ev : IsEvenV (aa M k e) := or.hv.2 h
    have ou : ¬ IsEvenV (bb M k e) := fun c => by
      have := or.hu.1 c
      rw [h] at this
      exact Bool.noConfusion this
    have le : I.lb e ≤ I.la e :=
      lv_le _ _ (I.hD.order _ _ (by rw [Sym2.eq_swap]; exact eq ▸ he) ev ou)
    exact Fin.lt_def.1 (lt_of_le_of_ne le (Ne.symm ne))

/-! ## The reading order -/

/-- The positions read strictly before `i` by the side `s`. -/
def past (s : Bool) (i : Fin I.S.N) : Finset (Fin I.S.N) := cond s (ivl (i.val + 1) I.S.N) (ivl 0 i.val)

/-- The same, with `i`. -/
def upto (s : Bool) (i : Fin I.S.N) : Finset (Fin I.S.N) := cond s (ivl i.val I.S.N) (ivl 0 (i.val + 1))

lemma past_sub_upto (s : Bool) (i : Fin I.S.N) : I.past s i ⊆ I.upto s i := by
  intro p hp
  cases s <;> simp only [past, upto, cond_true, cond_false, mem_ivl] at hp ⊢ <;> omega

lemma self_upto (s : Bool) (i : Fin I.S.N) : i ∈ I.upto s i := by
  have := i.isLt
  cases s <;> simp only [upto, cond_true, cond_false, mem_ivl] <;> omega

lemma self_not_past (s : Bool) (i : Fin I.S.N) : i ∉ I.past s i := by
  cases s <;> simp only [past, cond_true, cond_false, mem_ivl] <;> omega

/-- A block read before the block of `i` lies in the past of `i`. -/
lemma mem_past_of_blk {s : Bool} {i p : Fin I.S.N} (h : Before s (I.S.blk p) (I.S.blk i)) : p ∈ I.past s i := by
  have mono : Monotone I.S.blk := I.S.mono
  have pN := p.isLt
  cases s
  · change I.S.blk p < I.S.blk i at h
    have : p < i := by
      by_contra c
      exact absurd (mono (not_lt.1 c)) (not_le.2 h)
    exact mem_filter.2 ⟨mem_univ _, Nat.zero_le _, this⟩
  · change I.S.blk i < I.S.blk p at h
    have : i < p := by
      by_contra c
      exact absurd (mono (not_lt.1 c)) (not_le.2 h)
    exact mem_filter.2 ⟨mem_univ _, Nat.succ_le_of_lt this, pN⟩

/-- What is read up to `j` is not in a block read after the block of `j`. -/
lemma blk_upto {s : Bool} {j p : Fin I.S.N} (h : p ∈ I.upto s j) : ¬ Before s (I.S.blk j) (I.S.blk p) := by
  have mono : Monotone I.S.blk := I.S.mono
  cases s
  · simp only [upto, cond_false, mem_ivl] at h
    exact not_lt.2 (mono (show p ≤ j from Fin.le_def.2 (by omega)))
  · simp only [upto, cond_true, mem_ivl] at h
    exact not_lt.2 (mono (show j ≤ p from Fin.le_def.2 h.1))

/-- The position of the certificate of the level `r` for the side `s`. -/
def cpos (s : Bool) (r : Fin I.S.R) : Fin I.S.N := I.ps s r ⟨0, I.S.H_pos⟩

lemma blk_cpos (s : Bool) (r : Fin I.S.R) : I.S.blk (I.cpos s r) = r.val := I.S.blk_pos _ _

lemma cpos_inj {s : Bool} {r r' : Fin I.S.R} (h : I.cpos s r = I.cpos s r') : r = r' := (I.ps_inj h).2.1

/-- The certificate position is the first of its block in the reading order. -/
lemma cpos_first (s : Bool) (i : Fin I.S.N) (r : Fin I.S.R) (h : I.S.blk i = r.val) :
    cond s (i.val ≤ (I.cpos s r).val) ((I.cpos s r).val ≤ i.val) := by
  obtain ⟨⟨r', z⟩, e⟩ := I.S.pos.surjective i
  rw [← e, I.S.blk_pos] at h
  have rr : r' = r := Fin.ext h
  subst rr
  rw [← e]
  have H0 := I.S.H_pos
  unfold cpos ps
  cases s
  · change (I.S.pos (r', Sum.inl ⟨0, H0⟩)).val ≤ (I.S.pos (r', z)).val
    rcases z with t | t
    · rw [I.S.pos_inl, I.S.pos_inl]
      change 0 + _ ≤ _
      omega
    · rw [I.S.pos_inl, I.S.pos_inr]
      change 0 + _ ≤ _
      omega
  · change (I.S.pos (r', z)).val ≤ (I.S.pos (r', Sum.inr ⟨0, H0⟩)).val
    rcases z with t | t
    · have := t.isLt
      rw [I.S.pos_inl, I.S.pos_inr]
      change _ ≤ I.S.H + (I.S.H - (0 + 1)) + _
      omega
    · have := t.isLt
      rw [I.S.pos_inr, I.S.pos_inr]
      change _ ≤ I.S.H + (I.S.H - (0 + 1)) + _
      omega

/-! ## The configurations -/

noncomputable def ellv (ω : Fin I.S.N → Letter (V n ⊕ V n)) (v : V n) : ℝ := ellOf M (realG I.S ω) Y v

noncomputable def cl (_ : Inst B₀ M o k x Y BB) (a : ℝ) : ℝ := max 0 (min (3 / qP n) a)

lemma cl_range (a : ℝ) : 0 ≤ I.cl a ∧ I.cl a ≤ 3 / qP n :=
  ⟨le_max_left _ _, max_le (div_nonneg (by norm_num) (qP_pos n).le) (min_le_left _ _)⟩

/-- `ell` at `v` reads the odd word of the level of `v`. -/
lemma ellv_dep (v : V n) {ω ω' : Fin I.S.N → Letter (V n ⊕ V n)}
    (h : (I.S.words ω (I.S.lv (.inl v))).1 = (I.S.words ω' (I.S.lv (.inl v))).1) :
    I.ellv ω v = I.ellv ω' v := by
  classical
  have key : ∀ (ω ω' : Fin I.S.N → Letter (V n ⊕ V n)),
      (I.S.words ω (I.S.lv (.inl v))).1 = (I.S.words ω' (I.S.lv (.inl v))).1 →
      (realG I.S ω).filter (fun e => v ∈ e) ⊆ (realG I.S ω').filter (fun e => v ∈ e) := by
    intro ω ω' h e he
    obtain ⟨he, ve⟩ := mem_filter.1 he
    refine mem_filter.2 ⟨mem_realE.2 ?_, ve⟩
    obtain ⟨j, hj, pj⟩ := mem_image.1 (mem_realE.1 he)
    obtain ⟨sj, pn⟩ := (I.S.mem_selv ω j).1 hj
    have l : I.S.lv j = I.S.lv (.inl v) := by
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 pn
      have m : (.inl v : V n ⊕ V n) ∈ I.S.F.pe j := by rw [pj]; exact Sym2.mem_map.2 ⟨v, ve, rfl⟩
      rw [I.S.F.pe_of hu] at m
      rcases Sym2.mem_iff.1 m with c | c
      · rw [c]
      · rw [c]; exact I.S.hlv j u hu
    refine mem_image.2 ⟨j, (I.S.mem_selv ω' j).2 ⟨?_, pn⟩, pj⟩
    rw [l] at sj ⊢
    rwa [← h]
  have d : deg (realG I.S ω) v = deg (realG I.S ω') v := by
    unfold deg
    rw [Subset.antisymm (key ω ω' h) (key ω' ω h.symm)]
  unfold ellv ellOf dOf
  rw [d]

/-- The words of a block read before the block of `i`. -/
lemma words_past {s : Bool} {i : Fin I.S.N} {ω ω' : Fin I.S.N → Letter (V n ⊕ V n)}
    (ag : ∀ p ∈ I.past s i, ω p = ω' p) {q : Fin I.S.R} (h : Before s q.val (I.S.blk i)) :
    I.S.words ω q = I.S.words ω' q := by
  have key : ∀ z, ω (I.S.pos (q, z)) = ω' (I.S.pos (q, z)) := fun z =>
    ag _ (I.mem_past_of_blk (by rw [I.S.blk_pos]; exact h))
  exact Prod.ext (funext fun u => key _) (funext fun u => key _)

lemma ellv_past {s : Bool} {i : Fin I.S.N} {ω ω' : Fin I.S.N → Letter (V n ⊕ V n)}
    (ag : ∀ p ∈ I.past s i, ω p = ω' p) (v : V n) (h : Before s (I.S.lv (.inl v)).val (I.S.blk i)) :
    I.ellv ω v = I.ellv ω' v :=
  I.ellv_dep v (by rw [I.words_past ag h])

/-! ## The certificates, the survivors and the weights -/

noncomputable def Aind (ω : Fin I.S.N → Letter (V n ⊕ V n)) (e : Sym2 (V n)) : ℝ :=
  if (.inl (bb M k e) : V n ⊕ V n) ∈ certOf I.S.es I.S.m (I.wd (dir M k e) (I.S.words ω (I.lb e)))
  then 1 else 0

lemma Aind_01 (ω e) : I.Aind ω e = 0 ∨ I.Aind ω e = 1 := by
  unfold Aind; split_ifs
  exacts [Or.inr rfl, Or.inl rfl]

/-- The certificate reads the certificate position only. -/
lemma Aind_dep {ω ω' : Fin I.S.N → Letter (V n ⊕ V n)} (e : Sym2 (V n))
    (h : ω (I.cpos (dir M k e) (I.lb e)) = ω' (I.cpos (dir M k e) (I.lb e))) :
    I.Aind ω e = I.Aind ω' e := by
  have v : ∀ ω : Fin I.S.N → Letter (V n ⊕ V n),
      I.wd (dir M k e) (I.S.words ω (I.lb e)) ⟨0, I.S.H_pos⟩ = ω (I.cpos (dir M k e) (I.lb e)) := by
    intro ω
    unfold cpos
    cases dir M k e <;> rfl
  have c : certOf I.S.es I.S.m (I.wd (dir M k e) (I.S.words ω (I.lb e))) =
      certOf I.S.es I.S.m (I.wd (dir M k e) (I.S.words ω' (I.lb e))) := by
    refine certOf_congr _ _ ?_
    change I.wd (dir M k e) (I.S.words ω (I.lb e)) ⟨0, I.S.H_pos⟩ =
      I.wd (dir M k e) (I.S.words ω' (I.lb e)) ⟨0, I.S.H_pos⟩
    rw [v, v, h]
  unfold Aind
  rw [c]

/-- No test of `e` succeeded before the level of the second end. -/
def alive (ω : Fin I.S.N → Letter (V n ⊕ V n)) (e : Sym2 (V n)) : Prop :=
  ∀ i, Before (dir M k e) (I.S.blk i) (I.lb e).val → ¬ I.ChordTest (bb M k e) (aa M k e) (dir M k e) i ω

lemma alive_dep {ω ω' : Fin I.S.N → Letter (V n ⊕ V n)} (e : Sym2 (V n)) (i : Fin I.S.N)
    (ag : ∀ p ∈ I.past (dir M k e) i, ω p = ω' p)
    (h : ¬ Before (dir M k e) (I.S.blk i) (I.lb e).val) : I.alive ω e ↔ I.alive ω' e := by
  refine forall_congr' fun j => imp_congr_right fun bj => not_congr ?_
  refine Iff.of_eq (I.chordTest_dep _ _ _ j ω ω' fun p hp => ag p (I.mem_past_of_blk ?_))
  have := I.blk_upto (s := dir M k e) (j := j) (p := p) hp
  revert this bj h
  cases dir M k e <;> simp only [Before, cond_true, cond_false] <;> omega

noncomputable def mub (e : Sym2 (V n)) (_ : Inst B₀ M o k x Y BB) : ℝ := muI x (bb M k e)

noncomputable def ell' (ω : Fin I.S.N → Letter (V n ⊕ V n)) (e : Sym2 (V n)) : ℝ :=
  mm M Y x (bb M k e) + tt M Y x (bb M k e) * I.Aind ω e

noncomputable def th (_ : Inst B₀ M o k x Y BB) (e : Sym2 (V n)) : ℝ :=
  mm M Y x (bb M k e) + (1 - zetaP n) * (tt M Y x (bb M k e) * muI x (bb M k e))

open Classical in
noncomputable def alv (ω : Fin I.S.N → Letter (V n ⊕ V n)) (e : Sym2 (V n)) : ℝ :=
  if I.alive ω e then 1 else 0

lemma alv_01 (ω e) : 0 ≤ I.alv ω e ∧ I.alv ω e ≤ 1 := by
  unfold alv; split_ifs <;> norm_num

/-- The weight of the edge `e` at the tests of the position `i`. -/
noncomputable def wt (y : Sym2 (V n) → ℝ) (ω : Fin I.S.N → Letter (V n ⊕ V n)) (e : Sym2 (V n))
    (i : Fin I.S.N) : ℝ :=
  if I.la e = I.lb e then y e * (I.cl (I.ellv ω (aa M k e)) * I.cl (I.ellv ω (bb M k e)))
  else if Before (dir M k e) (I.S.blk i) (I.lb e).val then y e * (I.cl (I.ellv ω (aa M k e)) * I.th e)
  else y e * (I.cl (I.ellv ω (aa M k e)) * (I.ell' ω e * I.alv ω e))

/-- The hypotheses of the parameters. -/
structure Hyp (I : Inst B₀ M o k x Y BB) : Prop where
  good : (I.S.D (Gm M I.S)).Good
  joint : ∀ s r, CertJoint (I.fam s r) (zetaP n)
  hm : I.S.m = mP n
  hΔ : I.S.Δ = ΔP
  hqb : I.S.qb = zetaP n ^ 2
  q_small : qP n ≤ 1 / 36
  z_small : zetaP n ≤ 1 / 4000
  w_small : 10 * deltaP n ≤ 1
  d_pos : 0 < deltaP n

section Main

variable (P : I.Hyp) (y : Sym2 (V n) → ℝ) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1)
include P

lemma zeta_pos : 0 < zetaP n := Real.rpow_pos_of_pos (qP_pos n) _

lemma tt_bound (v : V n) : 0 ≤ tt M Y x v ∧ tt M Y x v ≤ 3 / qP n :=
  ⟨tt_nonneg I.hD I.pok P.q_small P.w_small P.d_pos v, tt_le I.hD I.pok P.q_small P.w_small P.d_pos v⟩

lemma ell'_range (ω e) : 0 ≤ I.ell' ω e ∧ I.ell' ω e ≤ 3 / qP n := by
  have r := lev_range I.hD I.pok P.q_small P.w_small P.d_pos (bb M k e) (i := I.Aind ω e) (I.Aind_01 ω e)
  have e1 : I.ell' ω e = lev M Y x (bb M k e) (I.Aind ω e) := by
    unfold ell' mm tt
    rcases I.Aind_01 ω e with h | h <;> rw [h] <;> ring
  rw [e1]
  exact r

lemma mu_range (e : Sym2 (V n)) : 0 ≤ muI x (bb M k e) := by
  refine muI_nonneg I.hD I.pok (fun S hS v => ?_) _
  rcases Iv_01 I.hD I.pok hS v with h | h <;> rw [h] <;> norm_num

lemma th_range (e : Sym2 (V n)) : 1 - zetaP n ≤ I.th e ∧ I.th e ≤ 1 := by
  have a := mm_mean (M := M) (Y := Y) I.hD I.pok P.d_pos (bb M k e)
  have m0 := (mm_range I.hD I.pok P.q_small P.w_small P.d_pos (bb M k e)).1
  have t0 := mul_nonneg (I.tt_bound P (bb M k e)).1 (I.mu_range P e)
  have z0 := I.zeta_pos P
  have eq : I.th e = 1 - zetaP n * (tt M Y x (bb M k e) * muI x (bb M k e)) := by
    unfold th
    linear_combination a
  have le : tt M Y x (bb M k e) * muI x (bb M k e) ≤ 1 := by linarith
  rw [eq]
  refine ⟨?_, ?_⟩
  · have := mul_le_of_le_one_right z0.le le; linarith
  · have := mul_nonneg z0.le t0; linarith

lemma one_le_L : (1 : ℝ) ≤ 3 / qP n := by
  rw [le_div_iff₀ (qP_pos n)]
  have := P.q_small
  linarith

/-- On a possible configuration `ell` is in its range. -/
lemma ell_possible {ω} (p : (I.S.D (Gm M I.S)).Possible ω) (v : V n) :
    realG I.S ω ∈ bsupp x I.F.pe ∧ I.ellv ω v = ellF M Y x v (realG I.S ω) ∧ I.cl (I.ellv ω v) = I.ellv ω v := by
  obtain ⟨sub, -, tw⟩ := I.sel_ok p
  have m : realG I.S ω ∈ bsupp x I.F.pe := mem_filter.2 ⟨mem_powerset.2 sub, tw⟩
  have e : I.ellv ω v = ellF M Y x v (realG I.S ω) := by
    unfold ellv ellOf dOf ellF
    rw [dg_deg I.hD I.pok sub]
  have r := ell_range I.hD I.pok P.q_small P.w_small P.d_pos v m
  refine ⟨m, e, ?_⟩
  unfold cl
  rw [e, min_eq_right r.2, max_eq_right r.1]

include hy

lemma wt_range (ω e i) : 0 ≤ I.wt y ω e i ∧ I.wt y ω e i ≤ (3 / qP n) ^ 2 := by
  have L1 := I.one_le_L P
  have L0 : (0 : ℝ) ≤ 3 / qP n := le_trans zero_le_one L1
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ 3 / qP n → 0 ≤ b → b ≤ 3 / qP n →
      0 ≤ y e * (a * b) ∧ y e * (a * b) ≤ (3 / qP n) ^ 2 := by
    intro a b a0 a1 b0 b1
    refine ⟨mul_nonneg (hy e).1 (mul_nonneg a0 b0), ?_⟩
    rw [sq]
    exact (mul_le_of_le_one_left (mul_nonneg a0 b0) (hy e).2).trans (mul_le_mul a1 b1 b0 L0)
  have ca := I.cl_range (I.ellv ω (aa M k e))
  have cb := I.cl_range (I.ellv ω (bb M k e))
  unfold wt
  split_ifs
  · exact key _ _ ca.1 ca.2 cb.1 cb.2
  · have t := I.th_range P e
    have z := P.z_small
    exact key _ _ ca.1 ca.2 (by linarith [t.1]) (le_trans t.2 L1)
  · have l := I.ell'_range P ω e
    have al := I.alv_01 ω e
    exact key _ _ ca.1 ca.2 (mul_nonneg l.1 al.1) ((mul_le_of_le_one_right l.1 al.2).trans l.2)

end Main

/-! ## Paying the successful tests -/

/-- The weight does not read what is not before an early position. -/
lemma wt_dep (y : Sym2 (V n) → ℝ) {e : Sym2 (V n)} (he : e ∈ freeE M) {i : Fin I.S.N}
    (far : Before (dir M k e) (I.la e).val (I.S.blk i)) (early : i ≠ I.cpos (dir M k e) (I.lb e))
    {ω ω' : Fin I.S.N → Letter (V n ⊕ V n)} (ag : ∀ p ∈ I.past (dir M k e) i, ω p = ω' p) :
    I.wt y ω e i = I.wt y ω' e i := by
  have ea : I.ellv ω (aa M k e) = I.ellv ω' (aa M k e) := I.ellv_past ag _ far
  unfold wt
  by_cases eq : I.la e = I.lb e
  · have eb : I.ellv ω (bb M k e) = I.ellv ω' (bb M k e) := by
      refine I.ellv_past ag _ ?_
      change Before _ (I.lb e).val _
      rw [← eq]; exact far
    rw [if_pos eq, if_pos eq, ea, eb]
  rw [if_neg eq, if_neg eq, ea]
  split_ifs with c
  · rfl
  have al : I.alv ω e = I.alv ω' e := by
    classical
    unfold alv
    exact if_congr (I.alive_dep e i ag c) rfl rfl
  have A : I.Aind ω e = I.Aind ω' e := by
    refine I.Aind_dep e (ag _ ?_)
    by_cases b : I.S.blk i = (I.lb e).val
    · have first := I.cpos_first (dir M k e) i (I.lb e) b
      have ne : i.val ≠ (I.cpos (dir M k e) (I.lb e)).val := fun h => early (Fin.ext h)
      have lt := (I.cpos (dir M k e) (I.lb e)).isLt
      unfold past
      cases h : dir M k e <;> rw [h] at first ne lt <;> simp only [cond_true, cond_false, mem_ivl] at first ⊢ <;>
        omega
    · refine I.mem_past_of_blk ?_
      rw [I.blk_cpos]
      revert c b
      cases dir M k e <;> simp only [Before, cond_true, cond_false] <;> omega
  unfold ell'
  rw [al, A]

/-- A position where a test succeeds is not a certificate position. -/
lemma test_pos {e : Sym2 (V n)} {i : Fin I.S.N} {ω} {u v : V n} {s : Bool} (h : I.ChordTest u v s i ω)
    (r : Fin I.S.R) : i ≠ I.cpos s r := by
  intro c
  have p := (I.chordTest_pos h (Gm M I.S)).2.1
  obtain ⟨r', t', e', et⟩ : ∃ r' t', I.ps s r' t' = i ∧ I.S.Early t'.val := by
    cases s
    exacts [p, p]
  have := (I.ps_inj (e'.trans c)).2.2
  rw [this] at et
  exact et.1 rfl

lemma test_far {e : Sym2 (V n)} {i : Fin I.S.N} {ω}
    (h : I.ChordTest (bb M k e) (aa M k e) (dir M k e) i ω) : Before (dir M k e) (I.la e).val (I.S.blk i) := by
  have p := (I.chordTest_pos h (Gm M I.S)).2.2
  unfold Before la
  revert p
  cases dir M k e <;> exact id

open Classical in
/-- The realised weight of the tests at the position `i`, over `Λ`. -/
noncomputable def pf (y : Sym2 (V n) → ℝ) (L : Finset (Sym2 (V n))) (s : Bool) (i : Fin I.S.N)
    (ω : Fin I.S.N → Letter (V n ⊕ V n)) : ℝ :=
  min 1 (∑ e ∈ L, if dir M k e = s ∧ I.ChordTest (bb M k e) (aa M k e) (dir M k e) i ω
    then I.wt y ω e i / (3 / qP n) ^ 2 else 0)

open Classical in
/-- The bound of the weight of `e`, at all its tests. -/
noncomputable def Bw (y : Sym2 (V n) → ℝ) (ω : Fin I.S.N → Letter (V n ⊕ V n)) (e : Sym2 (V n)) : ℝ :=
  if I.la e = I.lb e then y e * (I.cl (I.ellv ω (aa M k e)) * I.cl (I.ellv ω (bb M k e)))
  else y e * (I.cl (I.ellv ω (aa M k e)) * I.th e) +
    y e * (I.cl (I.ellv ω (aa M k e)) * (I.ell' ω e * I.alv ω e))

section Pay

variable (P : I.Hyp) (y : Sym2 (V n) → ℝ) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1)
  (L : Finset (Sym2 (V n))) (hL : L ⊆ freeE M) (hm : ∀ v, deg L v ≤ 1)
include P hy

lemma wt_le_Bw (ω e i) : I.wt y ω e i ≤ I.Bw y ω e ∧ 0 ≤ I.Bw y ω e := by
  have z := P.z_small
  have t := I.th_range P e
  have l := I.ell'_range P ω e
  have al := I.alv_01 ω e
  have ca := I.cl_range (I.ellv ω (aa M k e))
  have cb := I.cl_range (I.ellv ω (bb M k e))
  have a1 : 0 ≤ y e * (I.cl (I.ellv ω (aa M k e)) * I.th e) :=
    mul_nonneg (hy e).1 (mul_nonneg ca.1 (by linarith [t.1]))
  have a2 : 0 ≤ y e * (I.cl (I.ellv ω (aa M k e)) * (I.ell' ω e * I.alv ω e)) :=
    mul_nonneg (hy e).1 (mul_nonneg ca.1 (mul_nonneg l.1 al.1))
  unfold wt Bw
  by_cases eq : I.la e = I.lb e
  · rw [if_pos eq, if_pos eq]
    exact ⟨le_rfl, mul_nonneg (hy e).1 (mul_nonneg ca.1 cb.1)⟩
  rw [if_neg eq, if_neg eq]
  refine ⟨?_, add_nonneg a1 a2⟩
  split_ifs <;> linarith

lemma pf_range (s i ω) : 0 ≤ I.pf y L s i ω ∧ I.pf y L s i ω ≤ 1 := by
  refine ⟨le_min zero_le_one (sum_nonneg fun e _ => ?_), min_le_left _ _⟩
  split_ifs
  exacts [div_nonneg (I.wt_range P y hy ω e i).1 (sq_nonneg _), le_rfl]

omit hy in
include hL in
lemma pf_dep (s : Bool) (i : Fin I.S.N) : Dep (I.upto s i) (I.pf y L s i) := by
  classical
  intro ω ω' ag
  unfold pf
  congr 1
  refine sum_congr rfl fun e he => ?_
  by_cases d : dir M k e = s
  swap
  · rw [if_neg (fun c => d c.1), if_neg (fun c => d c.1)]
  have iff : I.ChordTest (bb M k e) (aa M k e) (dir M k e) i ω ↔
      I.ChordTest (bb M k e) (aa M k e) (dir M k e) i ω' := by
    refine Iff.of_eq (I.chordTest_dep _ _ _ i ω ω' fun p hp => ag p ?_)
    rw [← d]; exact hp
  by_cases t : I.ChordTest (bb M k e) (aa M k e) (dir M k e) i ω
  · have w : I.wt y ω e i = I.wt y ω' e i :=
      I.wt_dep y (hL he) (I.test_far t) (I.test_pos (e := e) t _)
        fun p hp => ag p (I.past_sub_upto _ _ (d ▸ hp))
    rw [if_pos ⟨d, t⟩, if_pos ⟨d, iff.1 t⟩, w]
  · rw [if_neg (fun c => t c.2), if_neg (fun c => t (iff.2 c.2))]

omit P hy in
/-- A local expectation reads the strict past only. -/
lemma loc_dep {s : Bool} {i : Fin I.S.N} {p f : (Fin I.S.N → Letter (V n ⊕ V n)) → ℝ}
    (hp : Dep (I.upto s i) p) (hf : Dep (I.upto s i) f) : Dep (I.past s i) (locExp p f i) := by
  intro ω ω' ag
  unfold locExp
  refine sum_congr rfl fun g _ => ?_
  have e : ∀ q ∈ I.upto s i, Function.update ω i g q = Function.update ω' i g q := by
    intro q hq
    by_cases c : q = i
    · rw [c, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne c, Function.update_of_ne c]
      refine ag q ?_
      have : q.val ≠ i.val := fun h => c (Fin.ext h)
      have := q.isLt
      unfold upto at hq
      unfold past
      cases s <;> simp only [cond_true, cond_false, mem_ivl] at hq ⊢ <;> omega
  rw [hp _ _ e, hf _ _ e]

/-- The local probability used by the side `s`. -/
noncomputable def pr_s (s : Bool) (i : Fin I.S.N) : (Fin I.S.N → Letter (V n ⊕ V n)) → ℝ :=
  cond s ((I.S.D (Gm M I.S)).pR i) ((I.S.D (Gm M I.S)).pL i)

omit hy in
lemma pr_s_nonneg (s i ω) : 0 ≤ I.pr_s s i ω := by
  cases s
  exacts [IData.pL_nonneg P.good i ω, IData.pR_nonneg P.good i ω]

omit P hy in
lemma pr_s_dep (s : Bool) (i : Fin I.S.N) : Dep (I.upto s i) (I.pr_s s i) := by
  have mono : Monotone (I.S.D (Gm M I.S)).blk := I.S.mono
  cases s
  · change Dep (ivl 0 (i.val + 1)) ((I.S.D (Gm M I.S)).pL i)
    refine (IData.pL_dep (D := I.S.D (Gm M I.S)) (j := i) mono).mono fun q hq => ?_
    rw [mem_ivl] at hq ⊢
    omega
  · change Dep (ivl i.val I.S.N) ((I.S.D (Gm M I.S)).pR i)
    refine (IData.pR_dep (D := I.S.D (Gm M I.S)) (i := i)).mono fun q hq => ?_
    rw [mem_ivl] at hq ⊢
    exact ⟨hq.1, q.isLt⟩

include hL in
/-- The sum of the local expectations (`V` in the article). -/
lemma loc_sum (s : Bool) {ω} (p : (I.S.D (Gm M I.S)).Possible ω) :
    ∑ i, locExp (I.pr_s s i) (I.pf y L s i) i ω ≤
      (∑ e ∈ L, if dir M k e = s then I.Bw y ω e else 0) / (3 / qP n) ^ 2 *
        (I.S.m * I.S.Δ * (3 * I.S.qb)) := by
  classical
  set Λ : ℝ := (3 / qP n) ^ 2 with hΛ
  have Λ0 : 0 ≤ Λ := sq_nonneg _
  have qb0 : 0 ≤ I.S.qb := by rw [P.hqb]; positivity
  set τ : Sym2 (V n) → Fin I.S.N → Letter (V n ⊕ V n) → ℝ := fun e i g =>
    if I.ChordTest (bb M k e) (aa M k e) (dir M k e) i (Function.update ω i g)
    then I.pr_s (dir M k e) i (Function.update ω i g) else 0 with hτ
  have τ0 : ∀ e i g, 0 ≤ τ e i g := fun e i g => by
    simp only [hτ]; split_ifs
    exacts [I.pr_s_nonneg P _ _ _, le_rfl]
  have each : ∀ i, locExp (I.pr_s s i) (I.pf y L s i) i ω ≤
      ∑ e ∈ L, ∑ g, (if dir M k e = s then I.Bw y ω e / Λ * τ e i g else 0) := by
    intro i
    unfold locExp
    rw [sum_comm]
    refine sum_le_sum fun g _ => ?_
    have p0 := I.pr_s_nonneg P s i (Function.update ω i g)
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) p0).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    by_cases d : dir M k e = s
    swap
    · rw [if_neg (fun c => d c.1), if_neg d, mul_zero]
    rw [if_pos d]
    by_cases t : I.ChordTest (bb M k e) (aa M k e) (dir M k e) i (Function.update ω i g)
    swap
    · rw [if_neg (fun c => t c.2), mul_zero]
      exact mul_nonneg (div_nonneg (I.wt_le_Bw P y hy ω e i).2 Λ0) (τ0 _ _ _)
    have w : I.wt y (Function.update ω i g) e i = I.wt y ω e i := by
      refine I.wt_dep y (hL he) (I.test_far t) (I.test_pos (e := e) t _) fun q hq => ?_
      exact Function.update_of_ne (fun (c : q = i) => I.self_not_past _ _ (c ▸ hq)) _ _
    rw [if_pos ⟨d, t⟩, w]
    simp only [hτ, if_pos t]
    rw [d, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (I.wt_le_Bw P y hy ω e i).1 Λ0) p0
  refine (sum_le_sum fun i _ => each i).trans ?_
  rw [sum_comm, sum_div, sum_mul]
  refine sum_le_sum fun e _ => ?_
  by_cases d : dir M k e = s
  swap
  · simp only [if_neg d, sum_const_zero, zero_div, zero_mul, le_refl]
  simp only [if_pos d, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (I.wt_le_Bw P y hy ω e (I.cpos s (I.lb e))).2 Λ0)
  have key := I.chordTest_danger qb0 p (bb M k e) (aa M k e) (dir M k e)
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun g _ => ?_)) key
  simp only [hτ]
  congr 1
  unfold pr_s
  cases dir M k e <;> rfl

include hL in
/-- **The payment bound**: the realised weight of the successful tests of one direction. -/
lemma pay_tail (s : Bool) (z : ℝ) :
    ∑ ω, (I.S.D (Gm M I.S)).law ω * (if z ≤ ∑ i, (I.pf y L s i ω -
        2 * (Real.exp 1 - 1) * locExp (I.pr_s s i) (I.pf y L s i) i ω) then 1 else 0) ≤ Real.exp (-z) := by
  classical
  have fz : ∀ i ω, ω i = 0 → I.pf y L s i ω = 0 := by
    intro i ω h
    unfold pf
    rw [sum_eq_zero fun e _ => if_neg fun c => (I.chordTest_pos c.2 (Gm M I.S)).1 h]
    exact min_eq_right zero_le_one
  have fpos : ∀ i ω, I.pf y L s i ω ≠ 0 → cond s ((I.S.D (Gm M I.S)).isE i) ((I.S.D (Gm M I.S)).isO i) := by
    intro i ω h
    by_contra c
    refine h ?_
    unfold pf
    rw [sum_eq_zero fun e _ => if_neg fun t => c ?_]
    · exact min_eq_right zero_le_one
    rw [← t.1]
    exact (I.chordTest_pos t.2 (Gm M I.S)).2.1
  have f0 := fun i ω => (I.pf_range P y hy L s i ω).1
  have f1 := fun i ω => (I.pf_range P y hy L s i ω).2
  have dp := I.pf_dep P y L hL s
  have wd := fun i => I.loc_dep (I.pr_s_dep s i) (dp i)
  cases s
  · exact IData.payR P.good (I.pf y L false) f0 f1 fz fpos dp wd z
  · exact IData.payL P.good (I.pf y L true) f0 f1 fz fpos dp wd z

end Pay

end Inst

end Combined.Draw
