module

public import RuskeySavage.Selection.Forbidden

@[expose] public section

/-!
# Only one vertex has to be watched

* `point_two`: two words of a reading which agree before an announcement give to the announced vertex no other edges than the
  two proposed ones, and at least one of them.
* `core`: two successful tests with a fixed letter announce the same uncovered vertex.
* `watched`: the relation `Gm` satisfies what the interval theorem needs.
* `interfaceT_of_lists : ListsExist → InterfaceT`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SimpleGraph RuskeySavage Combined SForest

/-! ## Words -/

section Words

variable {W : Type*} [Fintype W] [DecidableEq W] {F' : SForest W} {qb : ℝ} (K : CertFam F' qb)
  (es : List (Trial W)) (m : ℕ) (Δ : ℝ)

lemma sets_both (t : ℕ) (σ : RS W) (a : Letter W) :
    (ru m t σ a).early ∪ (ru m t σ a).late =
      σ.early ∪ σ.late ∪ (if t = 0 then ∅ else (annOf a).toFinset) := by
  unfold ru
  split_ifs with t0 last
  all_goals rcases a with _ | (o | c')
  all_goals ext x
  all_goals simp [annOf, RS.put, RS.fresh, *]
  all_goals try tauto
  all_goals (split_ifs <;> simp [Option.mem_toFinset, or_comm, or_left_comm, *] <;> tauto)

/-- A vertex of the announced sets was announced by an earlier letter. -/
lemma ann_pos {L : ℕ} (w : Fin L → Letter W) (v : W) : ∀ t,
    v ∈ (cst (ru m) RS.init w t).early ∨ v ∈ (cst (ru m) RS.init w t).late →
    ∃ u, ∃ h : u < L, u < t ∧ annOf (w ⟨u, h⟩) = some v := by
  intro t
  induction t with
  | zero => rintro (h | h) <;> exact absurd h (notMem_empty _)
  | succ t ih =>
    intro h
    rw [cst] at h
    split_ifs at h with c
    swap
    · obtain ⟨u, hu, lt, a⟩ := ih h
      exact ⟨u, hu, by omega, a⟩
    rw [← mem_union, sets_both, mem_union, mem_union] at h
    rcases h with h | h
    · obtain ⟨u, hu, lt, a⟩ := ih h
      exact ⟨u, hu, by omega, a⟩
    · split_ifs at h
      · exact absurd h (notMem_empty _)
      · exact ⟨t, c, by omega, by simpa using h⟩

lemma ann_mem {L : ℕ} (w : Fin L → Letter W) {v : W} {u : ℕ} (hu : u < L) (u0 : u ≠ 0)
    (a : annOf (w ⟨u, hu⟩) = some v) : ∀ t, u < t →
    v ∈ (cst (ru m) RS.init w t).early ∨ v ∈ (cst (ru m) RS.init w t).late := by
  intro t ht
  induction t, Nat.succ_le_of_lt ht using Nat.le_induction with
  | base =>
    rw [Nat.succ_eq_add_one, cst, dif_pos hu, ← mem_union, sets_both, if_neg u0, a]
    exact mem_union_right _ (by simp)
  | succ t ht ih =>
    rcases ih (by omega) with h | h
    · exact Or.inl (early_mono m w (Nat.le_succ t) h)
    · refine Or.inr ?_
      rw [cst]
      split_ifs with c
      · exact (sets_step m t _ _).2 h
      · exact h

variable (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) {up down : List W} (O : F'.Orders up down)
include h0 h1 O

/-- Along a word of positive mass, a vertex is not announced twice. -/
lemma once {w : Fin (rlen (trials up down) m) → Letter W} (hw : 0 < rp K (trials up down) m Δ w) {v : W}
    {u t : ℕ} (hu : u < rlen (trials up down) m) (ht : t < rlen (trials up down) m) (ut : u < t)
    (au : annOf (w ⟨u, hu⟩) = some v) (at' : annOf (w ⟨t, ht⟩) = some v) : False := by
  obtain ⟨c0, -, -, mono, ann⟩ := trace K m Δ h0 h1 O hw
  have a := (ann u hu v au).1.2.2.2.2
  have b := (ann t ht v at').1.2.2.2.1
  exact b ((mono (u + 1) t ut ht.le).coin v true a)

/-- A pres which is true later was already true just after the announcement. -/
lemma persist {w : Fin (rlen (trials up down) m) → Letter W} (hw : 0 < rp K (trials up down) m Δ w) {z j : W}
    {u t : ℕ} (hu : u < rlen (trials up down) m) (au : annOf (w ⟨u, hu⟩) = some z)
    (kind : j = z ∨ F'.par j = some z) (ut : u < t) (tl : t ≤ rlen (trials up down) m)
    (h : (cst (ru m) RS.init w t).s.pres j = some true) :
    (cst (ru m) RS.init w (u + 1)).s.pres j = some true := by
  obtain ⟨c0, -, -, mono, ann⟩ := trace K m Δ h0 h1 O hw
  obtain ⟨-, pz, kids⟩ := ann u hu z au
  have decided : (cst (ru m) RS.init w (u + 1)).s.pres j ≠ none := by
    rcases kind with c | c
    · intro c'
      rw [c] at c'
      exact Option.some_ne_none _ (pz.symm.trans c')
    · exact kids j c
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 decided
  have := (mono (u + 1) t ut tl).pres j b hb
  have bt : (some b : Option Bool) = some true := this.symm.trans h
  rw [hb, bt]

lemma pres_mono {w : Fin (rlen (trials up down) m) → Letter W} (hw : 0 < rp K (trials up down) m Δ w) {j : W}
    {t t' : ℕ} (tt : t ≤ t') (tl : t' ≤ rlen (trials up down) m)
    (h : (cst (ru m) RS.init w t).s.pres j = some true) :
    (cst (ru m) RS.init w t').s.pres j = some true := by
  obtain ⟨c0, -, -, mono, -⟩ := trace K m Δ h0 h1 O hw
  exact (mono t t' tt tl).pres j true h

/-- **Point (ii) of the reading proposition** for words. -/
theorem point_two {a₁ a₂ : Fin (rlen (trials up down) m) → Letter W}
    (h₁ : 0 < rp K (trials up down) m Δ a₁) (h₂ : 0 < rp K (trials up down) m Δ a₂) {t : ℕ}
    (ht : t < rlen (trials up down) m) (t0 : 1 ≤ t)
    (ag : ∀ i : Fin (rlen (trials up down) m), i.val < t → a₁ i = a₂ i) {v d : W}
    (av : annOf (a₁ ⟨t, ht⟩) = some v) (pd : F'.par d = some v) (sd : d ∈ fsel (trials up down) m a₁) :
    (∀ j, F'.par j = some v → j ∈ fsel (trials up down) m a₂ → j = d) ∧
      (v ∈ fsel (trials up down) m a₂ ∨ d ∈ fsel (trials up down) m a₂) := by
  obtain ⟨c0, e0, fin1, mono1, ann1⟩ := trace K m Δ h0 h1 O h₁
  obtain ⟨c0', e0', fin2, mono2, -⟩ := trace K m Δ h0 h1 O h₂
  have same : c0' = c0 := by
    rw [e0', e0, cst_congr (ru m) RS.init (w := a₂) (w' := a₁) fun i hi => (ag i (by omega)).symm]
  rw [same] at fin2
  obtain ⟨⟨q, -, pk, -, -⟩, -⟩ := ann1 t ht v av
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 pk
  have st : cst (ru m) RS.init a₂ t = cst (ru m) RS.init a₁ t :=
    cst_congr (ru m) RS.init fun i hi => (ag i hi).symm
  have p1 := (mono1 t (rlen (trials up down) m) ht.le le_rfl).pick v x hx
  have p2 : (cst (ru m) RS.init a₂ (rlen (trials up down) m)).s.pick v = some x :=
    (mono2 t (rlen (trials up down) m) ht.le le_rfl).pick v x (by rw [st]; exact hx)
  have pc : ∀ d' : W, (K.G c0).par d' = F'.par d' := fun d' => by rw [K.par_eq]
  -- the completion of a final state
  have compl : ∀ w : Fin (rlen (trials up down) m) → Letter W, (∃ u ∈ (K.G c0).runAll (trials up down) init,
        u.2.1 = (cst (ru m) RS.init w (rlen (trials up down) m)).s) →
      ∃ P C, Agrees (cst (ru m) RS.init w (rlen (trials up down) m)).s P C ∧
        (K.G c0).takenSet P C = fsel (trials up down) m w := by
    rintro w ⟨u, hu, e⟩
    set σ := (cst (ru m) RS.init w (rlen (trials up down) m)).s with hσ
    have ag' : Agrees σ (fun y => (σ.pick y).getD none) (fun y => (σ.coin y).getD false) :=
      ⟨fun y z h => by simp [h], fun y z h => by simp [h]⟩
    refine ⟨_, _, ag', ?_⟩
    have := ((K.G c0).reading_end (orders_G K O c0) u hu).2 _ _ (by rw [e]; exact ag')
    rw [this.1, e]
    rfl
  obtain ⟨P1, C1, A1, T1⟩ := compl a₁ fin1
  obtain ⟨P2, C2, A2, T2⟩ := compl a₂ fin2
  have taken : ∀ P C j, j ∈ (K.G c0).takenSet P C ↔ (K.G c0).taken P C j = true := fun P C j => by
    simp [takenSet]
  have xd : x = some d := by
    have t1 : (K.G c0).taken P1 C1 d = true := by
      rw [← taken, T1]; exact sd
    rw [(K.G c0).taken_child P1 C1 (by rw [pc]; exact pd)] at t1
    unfold outv at t1
    rw [if_pos q] at t1
    have e1 : P1 v = x := A1.1 v x p1
    split_ifs at t1
    · rw [Bool.and_eq_true] at t1
      exact e1.symm.trans (of_decide_eq_true t1.2)
    · exact e1.symm.trans (of_decide_eq_true t1)
  have e2 : P2 v = some d := (A2.1 v x p2).trans xd
  obtain ⟨only, one⟩ := (K.G c0).designated_edges q (by rw [pc]; exact pd) P2 C2 e2
  refine ⟨fun j pj sj => only j (by rw [pc]; exact pj) ?_, ?_⟩
  · rw [← taken, T2]; exact sj
  · rw [← T2, taken, taken]; exact one

end Words

/-! ## The tests of a datum -/

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))}

namespace Inst

variable (I : Inst B₀ M o k x Y BB)

/-! ### The two sides: `true` is the even word, `false` the odd one -/

def famF (s : Bool) (r : Fin I.S.R) : SForest (V n ⊕ V n) :=
  match s with
  | true => lf I.S.F I.S.lv I.S.hlv r
  | false => lfo I.S.F I.S.lv I.S.hlv I.S.h36 r

def fam : (s : Bool) → (r : Fin I.S.R) → CertFam (I.famF s r) I.S.qb
  | true, r => I.S.Ke r
  | false, r => I.S.Ko r

def wd (s : Bool) (z : I.S.Word × I.S.Word) : I.S.Word := cond s z.2 z.1

def ps (s : Bool) (r : Fin I.S.R) (t : Fin I.S.H) : Fin I.S.N :=
  I.S.pos (r, cond s (Sum.inr t) (Sum.inl t))

noncomputable def pr (s : Bool) (r : Fin I.S.R) (w : I.S.Word) : ℝ :=
  rp (I.fam s r) I.S.es I.S.m I.S.Δ w

/-- The probability of the letter `ℓ` at `t`, after the letters of `w` before `t`. -/
noncomputable def kr (s : Bool) (r : Fin I.S.R) (w : I.S.Word) (t : ℕ) (ℓ : Letter (V n ⊕ V n)) : ℝ :=
  rk (I.fam s r) I.S.es I.S.m I.S.Δ t (cst (ru I.S.m) RS.init w t) ℓ

lemma famF_par (s : Bool) (r) (j) : (I.famF s r).par j = if I.S.lv j = r then I.S.F.par j else none := by
  cases s <;> rfl

lemma famF_isP (s : Bool) (r) (v) : (I.famF s r).isP v = cond s (I.S.F.isP v) (!I.S.F.isP v) := by
  cases s <;> rfl

lemma famO (s : Bool) (r) : (I.famF s r).Orders I.S.up I.S.down := by
  cases s
  exacts [I.S.Oo r, I.S.Oe r]

lemma fam_eq (s : Bool) (r) (w) : I.pr s r w = cond s (I.S.Pe r w) (I.S.Po r w) := by
  cases s <;> rfl

variable {G : Fin I.S.N → Fin I.S.N → (Fin I.S.N → Letter (V n ⊕ V n)) →
  Finset (Letter (V n ⊕ V n) × Letter (V n ⊕ V n))}

lemma pr_words {ω} (h : (I.S.D G).Possible ω) (s : Bool) (r) : 0 < I.pr s r (I.wd s (I.S.words ω r)) := by
  obtain ⟨a, b, -⟩ := I.S.possible_words G h r
  rw [fam_eq]
  cases s
  exacts [a, b]

lemma sl_words {ω} (h : (I.S.D G).Possible ω) (s : Bool) (r) :
    I.S.sl (I.wd s (I.S.words ω r)) = I.S.sl (I.S.words ω r).1 := by
  obtain ⟨-, -, c⟩ := I.S.possible_words G h r
  cases s
  exacts [rfl, c.symm]

/-- A selected parent edge of a word of level `r` is a parent edge of level `r`. -/
lemma sl_sub (s : Bool) (r) {w : I.S.Word} (hw : 0 < I.pr s r w) {j : V n ⊕ V n} (hj : j ∈ I.S.sl w) :
    I.S.lv j = r ∧ I.S.F.par j ≠ none := by
  obtain ⟨c, P, C, -, ts, -⟩ := support (I.fam s r) I.S.m I.S.Δ (I.famO s r) I.S.Δ0 I.S.Δ1 hw
  have : j ∈ ((I.fam s r).G c).takenSet P C := by rw [ts]; exact hj
  have nr := takenSet_nonroot (I.fam s r) (I.famO s r) c P C this
  rw [(I.famF s r).mem_nonroot, famF_par] at nr
  split_ifs at nr with l
  · exact ⟨l, nr⟩
  · exact absurd rfl nr

/-- The contacts of the holes announced in the state of a word are selected. -/
lemma conE_sub {ω} (h : (I.S.D G).Possible ω) (s : Bool) (r) (t : ℕ) (tl : t ≤ rlen I.S.es I.S.m) :
    conE M I.S (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω r)) t) ⊆ realG I.S ω := by
  intro e he
  obtain ⟨-, ⟨j, pres, pj⟩, -⟩ := mem_filter.1 he
  set w := I.wd s (I.S.words ω r) with hw
  have pw := I.pr_words h s r
  rw [← hw] at pw
  have final := pres_mono (I.fam s r) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r) (w := w) pw
    (t' := rlen I.S.es I.S.m) tl le_rfl pres
  have sj : j ∈ I.S.sl w := mem_filter.2 ⟨mem_univ _, final⟩
  obtain ⟨l, p⟩ := I.sl_sub s r pw sj
  refine mem_realE.2 (mem_image.2 ⟨j, (I.S.mem_selv ω j).2 ⟨?_, p⟩, pj⟩)
  rw [l, ← I.sl_words h s r]
  exact sj

lemma midE_sub {ω} (ρ ρ' : Fin I.S.R) : midE I.S ω ρ ρ' ⊆ realG I.S ω := by
  intro e he
  obtain ⟨-, l, -, -, j, hj, lj, p, pj⟩ := mem_filter.1 he
  refine mem_realE.2 (mem_image.2 ⟨j, (I.S.mem_selv ω j).2 ⟨?_, p⟩, pj⟩)
  rw [lj]; exact hj

/-! ### Completions -/

/-- A letter of positive probability extends to a block of positive mass. -/
lemma complete_block {ω} (h : (I.S.D G).Possible ω) (s : Bool) (r) (t : Fin I.S.H) (ℓ : Letter (V n ⊕ V n))
    (hℓ : 0 < I.kr s r (I.wd s (I.S.words ω r)) t.val ℓ) :
    ∃ z : I.S.Word × I.S.Word, 0 < I.S.Pb r z ∧
      (∀ u : Fin I.S.H, u.val < t.val → I.wd s z u = I.wd s (I.S.words ω r) u) ∧ I.wd s z t = ℓ := by
  classical
  set w0 := I.wd s (I.S.words ω r) with hw0
  have pw : 0 < I.pr s r w0 := by rw [hw0]; exact I.pr_words h s r
  -- the word with its first `t + 1` letters fixed
  have ex : ∃ w : I.S.Word, 0 < I.pr s r w ∧ (∀ u : Fin I.S.H, u.val < t.val → w u = w0 u) ∧ w t = ℓ := by
    set w1 : I.S.Word := Function.update w0 t ℓ with hw1
    have ag : ∀ u : Fin I.S.H, u.val < t.val → w1 u = w0 u := fun u hu =>
      Function.update_of_ne (fun c => by rw [c] at hu; exact lt_irrefl _ hu) _ _
    have p0 : 0 < cpre (rk (I.fam s r) I.S.es I.S.m I.S.Δ) (ru I.S.m) RS.init w1 t.val := by
      rw [cpre_congr _ _ _ ag]
      refine prod_pos fun u _ => ?_
      exact rk_pos_of_rp (I.fam s r) I.S.es I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 pw u
    have p1 : 0 < cpre (rk (I.fam s r) I.S.es I.S.m I.S.Δ) (ru I.S.m) RS.init w1 (t.val + 1) := by
      have e : w1 t = ℓ := by rw [hw1, Function.update_self]
      have := cpre_succ (rk (I.fam s r) I.S.es I.S.m I.S.Δ) (ru I.S.m) RS.init w1 t
      change cpre (rk (I.fam s r) I.S.es I.S.m I.S.Δ) (ru I.S.m) RS.init w1 (t.val + 1) = _ at this
      rw [this, e, cst_congr (ru I.S.m) RS.init ag]
      exact mul_pos p0 hℓ
    have hsum := sum_prefix (rk (I.fam s r) I.S.es I.S.m I.S.Δ) (ru I.S.m)
      (rk_sum (I.fam s r) I.S.es I.S.m I.S.Δ) RS.init (m := t.val + 1) (L := rlen I.S.es I.S.m)
      t.isLt w1
    change (∑ w' : I.S.Word, _) = _ at hsum
    have p2 := lt_of_lt_of_eq p1 hsum.symm
    obtain ⟨w, -, ne⟩ := exists_ne_zero_of_sum_ne_zero p2.ne'
    split_ifs at ne with a
    swap
    · exact absurd rfl ne
    refine ⟨w, (rp_nonneg (I.fam s r) _ _ _ I.S.Δ0 I.S.Δ1 _).lt_of_ne' ne, fun u hu => ?_, ?_⟩
    · exact (a u (by omega)).trans (ag u hu)
    · rw [a t (Nat.lt_succ_self _), hw1, Function.update_self]
  obtain ⟨w, pwp, agw, wt⟩ := ex
  -- a word of the other parity with the same selection
  have Wpos : 0 < I.S.Wr r (I.S.sl w) := by
    rw [fam_eq] at pwp
    cases s
    · exact lt_of_lt_of_le pwp (I.S.Po_le_Wr r w)
    · exact lt_of_lt_of_le pwp (I.S.Pe_le_Wr r w)
  rw [fam_eq] at pwp
  cases s
  · change 0 < I.S.Po r w at pwp
    have : 0 < ∑ b, I.S.Pe r b * (if I.S.sl w = I.S.sl b then (1 : ℝ) else 0) := by
      rw [I.S.pe_Wr]; exact Wpos
    obtain ⟨b, -, ne⟩ := exists_ne_zero_of_sum_ne_zero this.ne'
    obtain ⟨pb, eq⟩ := mul_ne_zero_iff.1 ne
    split_ifs at eq with c
    swap
    · exact absurd rfl eq
    refine ⟨(w, b), ?_, agw, wt⟩
    unfold Setup.Pb
    rw [if_pos c, mul_one]
    exact div_pos (mul_pos pwp ((I.S.Pe_nonneg r b).lt_of_ne' pb)) Wpos
  · change 0 < I.S.Pe r w at pwp
    have : 0 < ∑ a, I.S.Po r a * (if I.S.sl a = I.S.sl w then (1 : ℝ) else 0) := Wpos
    obtain ⟨a, -, ne⟩ := exists_ne_zero_of_sum_ne_zero this.ne'
    obtain ⟨pa, eq⟩ := mul_ne_zero_iff.1 ne
    split_ifs at eq with c
    swap
    · exact absurd rfl eq
    refine ⟨(a, w), ?_, agw, wt⟩
    unfold Setup.Pb
    rw [if_pos c, mul_one]
    change 0 < I.S.Po r a * I.S.Pe r w / I.S.Wr r (I.S.sl a)
    rw [c]
    exact div_pos (mul_pos ((I.S.Po_nonneg r a).lt_of_ne' pa) pwp) Wpos

/-- A possible configuration with two chosen letters in two levels, after the same pasts. -/
lemma complete {ω} (h : (I.S.D G).Possible ω) (s : Bool) {rf rm : Fin I.S.R} (ne : rf ≠ rm)
    (tf tm : Fin I.S.H) (f g : Letter (V n ⊕ V n))
    (hf : 0 < I.kr (!s) rf (I.wd (!s) (I.S.words ω rf)) tf.val f)
    (hg : 0 < I.kr s rm (I.wd s (I.S.words ω rm)) tm.val g) :
    ∃ ω', (I.S.D G).Possible ω' ∧ (∀ ρ, ρ ≠ rf → ρ ≠ rm → I.S.words ω' ρ = I.S.words ω ρ) ∧
      (∀ u : Fin I.S.H, u.val < tf.val → I.wd (!s) (I.S.words ω' rf) u = I.wd (!s) (I.S.words ω rf) u) ∧
      I.wd (!s) (I.S.words ω' rf) tf = f ∧
      (∀ u : Fin I.S.H, u.val < tm.val → I.wd s (I.S.words ω' rm) u = I.wd s (I.S.words ω rm) u) ∧
      I.wd s (I.S.words ω' rm) tm = g := by
  obtain ⟨zf, pf, af, ef⟩ := I.complete_block h (!s) rf tf f hf
  obtain ⟨zm, pm, am, em⟩ := I.complete_block h s rm tm g hg
  set Wn : Fin I.S.R → I.S.Word × I.S.Word :=
    Function.update (Function.update (I.S.words ω) rf zf) rm zm with hWn
  set ω' := I.S.glue Wn with hω'
  have words : I.S.words ω' = Wn := I.S.wordsEquiv.right_inv Wn
  have wf : I.S.words ω' rf = zf := by
    rw [words, hWn, Function.update_of_ne ne, Function.update_self]
  have wm : I.S.words ω' rm = zm := by rw [words, hWn, Function.update_self]
  have other : ∀ ρ, ρ ≠ rf → ρ ≠ rm → I.S.words ω' ρ = I.S.words ω ρ := fun ρ a b => by
    rw [words, hWn, Function.update_of_ne b, Function.update_of_ne a]
  have pb : ∀ ρ, 0 < I.S.Pb ρ (I.S.words ω' ρ) := by
    intro ρ
    by_cases a : ρ = rm
    · subst a; rw [wm]; exact pm
    by_cases b : ρ = rf
    · subst b; rw [wf]; exact pf
    rw [other ρ b a]
    obtain ⟨p, q, c⟩ := I.S.possible_words G h ρ
    unfold Setup.Pb
    rw [if_pos c, mul_one]
    exact div_pos (mul_pos p q) (lt_of_lt_of_le p (I.S.Po_le_Wr ρ _))
  have Pi : 0 < I.S.Pi ω' := prod_pos fun ρ _ => pb ρ
  refine ⟨ω', fun i => lt_of_lt_of_le Pi (self_le_marg _ I.S.Pi_nonneg _), other, ?_, ?_, ?_, ?_⟩
  · rw [wf]; exact af
  · rw [wf]; exact ef
  · rw [wm]; exact am
  · rw [wm]; exact em

/-! ### The watching lemma -/

/-- Level `ρ` is strictly between `a` and `b`. -/
def Btw (a b ρ : Fin I.S.R) : Prop := (a < ρ ∧ ρ < b) ∨ (b < ρ ∧ ρ < a)

/-- The test graph: `rf, tf, f` is the fixed letter (side `!s`), `rm, tm, g` the moving one. -/
noncomputable def tK (ω : Fin I.S.N → Letter (V n ⊕ V n)) (s : Bool) (rf : Fin I.S.R) (tf : ℕ)
    (f : Letter (V n ⊕ V n)) (rm : Fin I.S.R) (tm : ℕ) (g : Letter (V n ⊕ V n)) : Finset (Sym2 (V n)) :=
  M ∪ conE M I.S (ru I.S.m tf (cst (ru I.S.m) RS.init (I.wd (!s) (I.S.words ω rf)) tf) f) ∪
    conE M I.S (ru I.S.m tm (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω rm)) tm) g) ∪
    cond s (midE I.S ω rm rf) (midE I.S ω rf rm)

/-- A successful test of the moving letter `g`, announcing the hole `b`. -/
structure Test (ω : Fin I.S.N → Letter (V n ⊕ V n)) (s : Bool) (rf : Fin I.S.R) (tf : Fin I.S.H)
    (f : Letter (V n ⊕ V n)) (a : V n) (rm : Fin I.S.R) (tm : Fin I.S.H) (g : Letter (V n ⊕ V n))
    (b : V n) : Prop where
  side : cond s (rm < rf) (rf < rm)
  early : I.S.Early tm.val
  pos : 0 < I.kr s rm (I.wd s (I.S.words ω rm)) tm.val g
  ann : annOf g = some (.inl b)
  hole : b ∈ holes M
  cyc : CycleThrough (I.tK ω s rf tf.val f rm tm.val g) a b

/-- **The watching lemma.** Two successful tests of the same fixed letter announce the same hole. -/
theorem core {ω} (h : (I.S.D G).Possible ω) (s : Bool) {rf : Fin I.S.R} {tf : Fin I.S.H}
    {f : Letter (V n ⊕ V n)} {a : V n} (ahole : a ∈ holes M) (etf : I.S.Early tf.val)
    (fpos : 0 < I.kr (!s) rf (I.wd (!s) (I.S.words ω rf)) tf.val f) (fann : annOf f = some (.inl a))
    {r₀ r₁ : Fin I.S.R} {t₀ t₁ : Fin I.S.H} {g₀ g₁ : Letter (V n ⊕ V n)} {b₀ b₁ : V n}
    (T0 : I.Test ω s rf tf f a r₀ t₀ g₀ b₀) (T1 : I.Test ω s rf tf f a r₁ t₁ g₁ b₁)
    (later : (r₁ = r₀ ∧ t₀.val ≤ t₁.val) ∨ cond s (r₁ < r₀) (r₀ < r₁)) : b₁ = b₀ := by
  classical
  have hD := I.hD
  let len := rlen I.S.es I.S.m
  have tl : ∀ t : Fin I.S.H, t.val < len := fun t => t.isLt
  have rne : ∀ {r : Fin I.S.R}, cond s (r < rf) (rf < r) → rf ≠ r := by
    intro r hr
    cases s
    exacts [ne_of_lt hr, (ne_of_lt hr).symm]
  -- the two completions
  obtain ⟨ω0, p0, o0, af0, ef0, am0, em0⟩ :=
    I.complete h s (rne T0.side) tf t₀ f g₀ fpos T0.pos
  obtain ⟨ω1, p1, o1, af1, ef1, am1, em1⟩ :=
    I.complete h s (rne T1.side) tf t₁ f g₁ fpos T1.pos
  -- states after the fixed and the moving letters
  have after : ∀ (ω' : Fin I.S.N → Letter (V n ⊕ V n)) (s' : Bool) (r : Fin I.S.R) (t : Fin I.S.H)
      (ℓ : Letter (V n ⊕ V n)),
      (∀ u : Fin I.S.H, u.val < t.val → I.wd s' (I.S.words ω' r) u = I.wd s' (I.S.words ω r) u) →
      I.wd s' (I.S.words ω' r) t = ℓ →
      ru I.S.m t.val (cst (ru I.S.m) RS.init (I.wd s' (I.S.words ω r)) t.val) ℓ =
        cst (ru I.S.m) RS.init (I.wd s' (I.S.words ω' r)) (t.val + 1) := by
    intro ω' s' r t ℓ ag e
    rw [show cst (ru I.S.m) RS.init (I.wd s' (I.S.words ω' r)) (t.val + 1) =
        ru I.S.m t.val (cst (ru I.S.m) RS.init (I.wd s' (I.S.words ω' r)) t.val)
          (I.wd s' (I.S.words ω' r) t) from cst_succ _ _ _ t, e, cst_congr (ru I.S.m) RS.init ag]
  have F0 := after ω0 (!s) rf tf f af0 ef0
  have M0 := after ω0 s r₀ t₀ g₀ am0 em0
  have F1 := after ω1 (!s) rf tf f af1 ef1
  have M1 := after ω1 s r₁ t₁ g₁ am1 em1
  set H0 := M ∪ realG I.S ω0 with hH0
  set H1 := M ∪ realG I.S ω1 with hH1
  set K0 := I.tK ω s rf tf.val f r₀ t₀.val g₀ with hK0
  set K1 := I.tK ω s rf tf.val f r₁ t₁.val g₁ with hK1
  -- the blocks strictly between are those of `ω`
  have midsame : ∀ (ω' : Fin I.S.N → Letter (V n ⊕ V n)) (r : Fin I.S.R),
      (∀ ρ, ρ ≠ rf → ρ ≠ r → I.S.words ω' ρ = I.S.words ω ρ) →
      cond s (midE I.S ω r rf) (midE I.S ω rf r) ⊆ realG I.S ω' := by
    intro ω' r other e he
    have key : ∀ ρ ρ' : Fin I.S.R, (∀ q, ρ < q → q < ρ' → q ≠ rf ∧ q ≠ r) → e ∈ midE I.S ω ρ ρ' →
        e ∈ realG I.S ω' := by
      intro ρ ρ' ok me
      obtain ⟨-, q, l1, l2, j, hj, lj, p, pj⟩ := mem_filter.1 me
      refine I.midE_sub ρ ρ' (mem_filter.2 ⟨mem_univ _, q, l1, l2, j, ?_, lj, p, pj⟩)
      rw [other q (ok q l1 l2).1 (ok q l1 l2).2]; exact hj
    cases s
    · exact key rf r (fun q a b => ⟨(ne_of_lt a).symm, ne_of_lt b⟩) he
    · exact key r rf (fun q a b => ⟨ne_of_lt b, (ne_of_lt a).symm⟩) he
  have sub : ∀ (ω' : Fin I.S.N → Letter (V n ⊕ V n)) (p' : (I.S.D G).Possible ω') (r : Fin I.S.R)
      (t : Fin I.S.H) (ℓ : Letter (V n ⊕ V n)),
      (∀ ρ, ρ ≠ rf → ρ ≠ r → I.S.words ω' ρ = I.S.words ω ρ) →
      ru I.S.m tf.val (cst (ru I.S.m) RS.init (I.wd (!s) (I.S.words ω rf)) tf.val) f =
        cst (ru I.S.m) RS.init (I.wd (!s) (I.S.words ω' rf)) (tf.val + 1) →
      ru I.S.m t.val (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω r)) t.val) ℓ =
        cst (ru I.S.m) RS.init (I.wd s (I.S.words ω' r)) (t.val + 1) →
      I.tK ω s rf tf.val f r t.val ℓ ⊆ M ∪ realG I.S ω' := by
    intro ω' p' r t ℓ other Fe Me e he
    unfold tK at he
    rw [Fe, Me] at he
    simp only [mem_union] at he
    rcases he with ((he | he) | he) | he
    · exact mem_union_left _ he
    · exact mem_union_right _ (I.conE_sub p' (!s) rf _ (tl tf) he)
    · exact mem_union_right _ (I.conE_sub p' s r _ (tl t) he)
    · exact mem_union_right _ (midsame ω' r other he)
  have K0H : K0 ⊆ H0 := sub ω0 p0 r₀ t₀ g₀ o0 F0 M0
  have K1H : K1 ⊆ H1 := sub ω1 p1 r₁ t₁ g₁ o1 F1 M1
  -- degrees
  have deg2 : ∀ (ω' : Fin I.S.N → Letter (V n ⊕ V n)), (I.S.D G).Possible ω' →
      ∀ v, ((edgeGraph (M ∪ realG I.S ω')).neighborSet v).ncard ≤ 2 := by
    intro ω' p' v
    obtain ⟨-, degG, -⟩ := I.sel_ok p'
    refine (ncard_le_deg _ v).trans ?_
    have h1 : deg (M ∪ realG I.S ω') v ≤ deg M v + deg (realG I.S ω') v := by
      unfold deg
      rw [filter_union]
      exact card_union_le _ _
    have h2 := degG v
    have h3 : deg M v ≤ 1 := hD.maximal.1.2 v
    unfold bdem at h2
    omega
  have adj : ∀ (E : Finset (Sym2 (V n))) (u v : V n), (edgeGraph E).Adj u v ↔ s(u, v) ∈ E ∧ u ≠ v :=
    fun E u v => fromEdgeSet_adj _
  have mono : ∀ E E' : Finset (Sym2 (V n)), E ⊆ E' → edgeGraph E ≤ edgeGraph E' :=
    fun E E' le u v huv => (adj E' u v).2 ⟨le ((adj E u v).1 huv).1, ((adj E u v).1 huv).2⟩
  have noM : ∀ z ∈ holes M, ∀ y, s(z, y) ∉ M := by
    intro z hz y c
    have m0 : deg M z = 0 := (mem_filter.1 hz).2
    unfold deg at m0
    rw [card_eq_zero, filter_eq_empty_iff] at m0
    exact m0 c (Sym2.mem_mk_left _ _)
  -- parities
  have par : ∀ (ω' : Fin I.S.N → Letter (V n ⊕ V n)), (I.S.D G).Possible ω' → ∀ (s' : Bool) (r : Fin I.S.R)
      (t : Fin I.S.H), I.S.Early t.val → ∀ z : V n, annOf (I.wd s' (I.S.words ω' r) t) = some (.inl z) →
      (IsEvenV z ↔ s' = true) ∧ I.S.lv (.inl z) = r := by
    intro ω' p' s' r t et z an
    obtain ⟨c, -, -, -, ann⟩ := trace (I.fam s' r) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s' r)
      (I.pr_words p' s' r)
    obtain ⟨⟨q, ip, -⟩, -⟩ := ann t.val (tl t) (.inl z) an
    rw [(I.fam s' r).isP_eq, famF_isP, I.isP_inl] at ip
    have qv := (I.fam s' r).qpos _ _ q
    have l : I.S.lv (.inl z) = r := by
      by_contra c'
      have : (I.famF s' r).q (.inl z) = 0 := by
        cases s' <;> exact if_neg c'
      rw [this] at qv
      exact lt_irrefl _ qv
    refine ⟨?_, l⟩
    cases s' <;> simp at ip <;> simp [ip]
  have em0' : annOf (I.wd s (I.S.words ω0 r₀) t₀) = some (.inl b₀) := by rw [em0]; exact T0.ann
  have em1' : annOf (I.wd s (I.S.words ω1 r₁) t₁) = some (.inl b₁) := by rw [em1]; exact T1.ann
  have ef0' : annOf (I.wd (!s) (I.S.words ω0 rf) tf) = some (.inl a) := by rw [ef0]; exact fann
  obtain ⟨b0side, b0lv⟩ := par ω0 p0 s r₀ t₀ T0.early b₀ em0'
  obtain ⟨b1side, b1lv⟩ := par ω1 p1 s r₁ t₁ T1.early b₁ em1'
  obtain ⟨aside, alv⟩ := par ω0 p0 (!s) rf tf etf a ef0'
  have ab : a ≠ b₀ := by
    intro c
    rw [c, b0side] at aside
    cases s <;> simp at aside
  -- the path left by the first test
  obtain ⟨u0, c, hc, ac, bc⟩ := T0.cyc
  set c' := c.rotate b₀ bc with hc'
  have cyc' : c'.IsCycle := hc.rotate bc
  have ac' : a ∈ c'.support := by rw [Walk.mem_support_rotate_iff]; exact ac
  obtain ⟨s1, h1, q, eq1⟩ : ∃ v, ∃ h1 : (edgeGraph K0).Adj b₀ v, ∃ q : (edgeGraph K0).Walk v b₀,
      c' = Walk.cons h1 q := by
    cases e : c' with
    | nil => rw [e] at cyc'; exact absurd cyc' Walk.IsCycle.not_of_nil
    | cons h1 q => exact ⟨_, h1, q, rfl⟩
  have len3 := cyc'.three_le_length
  rw [eq1, Walk.length_cons] at len3
  have qp : q.IsPath := by
    have := cyc'
    rw [eq1, Walk.cons_isCycle_iff] at this
    exact this.1
  obtain ⟨s2, h2, p', eq2⟩ := Walk.exists_eq_cons_of_ne h1.ne q.reverse
  have pp : p'.IsPath ∧ b₀ ∉ p'.support := by
    have := qp.reverse
    rw [eq2, Walk.cons_isPath_iff] at this
    exact this
  have s12 : s2 ≠ s1 := by
    intro e
    have l : q.reverse.length = p'.length + 1 := by rw [eq2, Walk.length_cons]
    have z : p'.length = 0 := by
      have : ∀ w : (edgeGraph K0).Walk s2 s1, w.IsPath → w.length = 0 := by
        intro w hw
        subst e
        rw [Walk.isPath_iff_eq_nil] at hw
        rw [hw, Walk.length_nil]
      exact this p' pp.1
    rw [Walk.length_reverse] at l
    omega
  have suppq : ∀ z, z ∈ c'.support → z = b₀ ∨ z ∈ p'.support := by
    intro z hz
    rw [eq1, Walk.support_cons, List.mem_cons] at hz
    rcases hz with hz | hz
    · exact Or.inl hz
    rw [← List.mem_reverse, ← Walk.support_reverse, eq2, Walk.support_cons, List.mem_cons] at hz
    exact hz
  have ap : a ∈ p'.support := (suppq a ac').resolve_left ab
  -- the two contacts proposed for `b₀`
  have c1 : s(b₀, s1) ∈ K0 ∧ b₀ ≠ s1 := (adj _ _ _).1 h1
  have c2 : s(b₀, s2) ∈ K0 ∧ b₀ ≠ s2 := (adj _ _ _).1 h2
  have inR : ∀ y, s(b₀, y) ∈ K0 → s(b₀, y) ∈ realG I.S ω0 := fun y hy =>
    (mem_union.1 (K0H hy)).resolve_left (noM b₀ T0.hole y)
  -- the edges at `b₀` in a configuration
  have atb : ∀ (ω' : Fin I.S.N → Letter (V n ⊕ V n)), (I.S.D G).Possible ω' → ∀ e : Sym2 (V n),
      b₀ ∈ e → e ∈ realG I.S ω' → ∃ j, (j = .inl b₀ ∨ (I.famF s r₀).par j = some (.inl b₀)) ∧
        j ∈ fsel I.S.es I.S.m (I.wd s (I.S.words ω' r₀)) ∧ I.S.F.pe j = Sym2.map Sum.inl e := by
    intro ω' p'' e be he
    obtain ⟨j, hj, pn, pj⟩ := I.mem_outG_at (v := .inl b₀) (Sym2.mem_map.2 ⟨b₀, be, rfl⟩) (mem_realE.1 he)
    rw [b0lv] at hj
    refine ⟨j, ?_, ?_, pj⟩
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 pn
      have : (.inl b₀ : V n ⊕ V n) ∈ I.S.F.pe j := by rw [pj]; exact Sym2.mem_map.2 ⟨b₀, be, rfl⟩
      rw [I.S.F.pe_of hv] at this
      rcases Sym2.mem_iff.1 this with c3 | c3
      · exact Or.inl c3.symm
      · refine Or.inr ?_
        have l : I.S.lv j = r₀ := by rw [← b0lv, c3]; exact I.S.hlv j v hv
        rw [famF_par, if_pos l, hv, c3]
    · change j ∈ I.S.sl _
      rw [I.sl_words p'' s r₀]; exact hj
  -- the designated child
  obtain ⟨j1, k1, sj1, pj1⟩ := atb ω0 p0 _ (Sym2.mem_mk_left _ _) (inR s1 c1.1)
  obtain ⟨j2, k2, sj2, pj2⟩ := atb ω0 p0 _ (Sym2.mem_mk_left _ _) (inR s2 c2.1)
  have j12 : j1 ≠ j2 := by
    intro c3
    rw [c3, pj2] at pj1
    exact s12 (Sym2.congr_right.1 (Sym2.map.injective Sum.inl_injective pj1))
  obtain ⟨d, pd, sd, twoj⟩ : ∃ d, (I.famF s r₀).par d = some (.inl b₀) ∧
      d ∈ fsel I.S.es I.S.m (I.wd s (I.S.words ω0 r₀)) ∧
      ∀ j, (j = .inl b₀ ∨ j = d) → j = j1 ∨ j = j2 := by
    rcases k1 with e1 | e1 <;> rcases k2 with e2 | e2
    · exact absurd (e1.trans e2.symm) j12
    · refine ⟨j2, e2, sj2, fun j hj => ?_⟩
      rcases hj with hj | hj
      exacts [Or.inl (hj.trans e1.symm), Or.inr hj]
    · refine ⟨j1, e1, sj1, fun j hj => ?_⟩
      rcases hj with hj | hj
      exacts [Or.inr (hj.trans e2.symm), Or.inl hj]
    · -- two children of `b₀` cannot both be taken
      exfalso
      obtain ⟨c4, P, C, -, ts, -⟩ := support (I.fam s r₀) I.S.m I.S.Δ (I.famO s r₀) I.S.Δ0 I.S.Δ1
        (I.pr_words p0 s r₀)
      have one : ∀ j, (I.famF s r₀).par j = some (.inl b₀) → j ∈ fsel I.S.es I.S.m (I.wd s (I.S.words ω0 r₀)) →
          P (.inl b₀) = some j := by
        intro j pj sj
        have tj : j ∈ ((I.fam s r₀).G c4).takenSet P C := by
          change j ∈ ((I.fam s r₀).G c4).takenSet P C
          rw [ts]; exact sj
        rw [takenSet, mem_filter] at tj
        have pj' : ((I.fam s r₀).G c4).par j = some (.inl b₀) := by rw [(I.fam s r₀).par_eq]; exact pj
        have t2 := tj.2
        rw [((I.fam s r₀).G c4).taken_child P C pj'] at t2
        unfold outv at t2
        split_ifs at t2
        · rw [Bool.and_eq_true] at t2; exact of_decide_eq_true t2.2
        · exact of_decide_eq_true t2
        · exact of_decide_eq_true t2
      exact j12 (Option.some.inj ((one j1 e1 sj1).symm.trans (one j2 e2 sj2)))
  -- point (ii)
  have ag10 : ∀ u : Fin I.S.H, u.val < t₀.val →
      I.wd s (I.S.words ω1 r₀) u = I.wd s (I.S.words ω r₀) u := by
    intro u hu
    rcases later with ⟨e, le⟩ | far
    · rw [← e]; exact am1 u (lt_of_lt_of_le hu le)
    · have n1 : r₀ ≠ r₁ := by
        cases s
        exacts [ne_of_lt far, (ne_of_lt far).symm]
      rw [o1 r₀ (rne T0.side).symm n1]
  have t00 : 1 ≤ t₀.val := Nat.one_le_iff_ne_zero.2 T0.early.1
  have two := point_two (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀)
    (a₁ := I.wd s (I.S.words ω0 r₀)) (a₂ := I.wd s (I.S.words ω1 r₀)) (I.pr_words p0 s r₀)
    (I.pr_words p1 s r₀) (tl t₀) t00 (fun u hu => (am0 u hu).trans (ag10 u hu).symm) em0' pd sd
  -- the edges of `b₀` in the second configuration are among the two contacts
  have only : ∀ y, (edgeGraph H1).Adj b₀ y → y = s2 ∨ y = s1 := by
    intro y hy
    obtain ⟨my, -⟩ := (adj _ _ _).1 hy
    have yR : s(b₀, y) ∈ realG I.S ω1 := (mem_union.1 my).resolve_left (noM b₀ T0.hole y)
    obtain ⟨j, kj, sj, pj⟩ := atb ω1 p1 _ (Sym2.mem_mk_left _ _) yR
    have : j = .inl b₀ ∨ j = d := by
      rcases kj with e | e
      · exact Or.inl e
      · exact Or.inr (two.1 j e sj)
    rcases twoj j this with e | e
    · right
      rw [e, pj1] at pj
      exact (Sym2.congr_right.1 (Sym2.map.injective Sum.inl_injective pj)).symm
    · left
      rw [e, pj2] at pj
      exact (Sym2.congr_right.1 (Sym2.map.injective Sum.inl_injective pj)).symm
  have some1 : (edgeGraph H1).Adj b₀ s2 ∨ (edgeGraph H1).Adj b₀ s1 := by
    have : ∃ j, (j = .inl b₀ ∨ j = d) ∧ j ∈ fsel I.S.es I.S.m (I.wd s (I.S.words ω1 r₀)) := by
      rcases two.2 with h' | h'
      exacts [⟨_, Or.inl rfl, h'⟩, ⟨_, Or.inr rfl, h'⟩]
    obtain ⟨j, kj, sj⟩ := this
    have pw := I.pr_words p1 s r₀
    obtain ⟨l, pn⟩ := I.sl_sub s r₀ pw sj
    have inG : I.S.F.pe j ∈ I.S.outG ω1 := by
      refine mem_image_of_mem _ ((I.S.mem_selv ω1 j).2 ⟨?_, pn⟩)
      rw [l, ← I.sl_words p1 s r₀]; exact sj
    rcases twoj j kj with e | e
    · right
      refine (adj _ _ _).2 ⟨mem_union_right _ (mem_realE.2 ?_), c1.2⟩
      rw [← pj1, ← e]; exact inG
    · left
      refine (adj _ _ _).2 ⟨mem_union_right _ (mem_realE.2 ?_), c2.2⟩
      rw [← pj2, ← e]; exact inG
  -- a vertex announced by an early letter of positive probability, seen on the path
  obtain ⟨u1, c2', hc2, ac2, bc2⟩ := T1.cyc
  -- the level of an edge of the path which is not in `M`
  have far10 : r₁ = r₀ ∨ cond s (r₁ < r₀) (r₀ < r₁) := later.imp (fun e => e.1) id
  have lvle : ∀ (z : V n), cond s (r₁ ≤ I.S.lv (.inl z)) (I.S.lv (.inl z) ≤ r₁) → True := fun _ _ => trivial
  -- the edges of `K0` at a hole
  have holeEdge : ∀ (z : V n), z ∈ holes M → ∀ y, s(z, y) ∈ K0 →
      (I.S.lv (.inl z) = rf ∧ (IsEvenV z ↔ (!s) = true)) ∨
      (I.S.lv (.inl z) = r₀ ∧ (IsEvenV z ↔ s = true) ∧
        ((.inl z : V n ⊕ V n) ∈
            (ru I.S.m t₀.val (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω r₀)) t₀.val) g₀).early ∨
          (.inl z : V n ⊕ V n) ∈
            (ru I.S.m t₀.val (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω r₀)) t₀.val) g₀).late)) ∨
      I.Btw rf r₀ (I.S.lv (.inl z)) := by
    intro z zh y hy
    have zy : z ≠ y := by
      intro c3
      have := K0H hy
      rcases mem_union.1 this with m | m
      · exact noM z zh y m
      · have := (mem_freeE.1 (supp_free hD ((I.sel_ok p0).1 m))).1
        rw [c3] at this
        exact (Q n).loopless.irrefl y this
    -- the witness of a contact is `z` itself, holes being independent
    have witness : ∀ (s' : Bool) (r : Fin I.S.R) (t : ℕ) (ω' : Fin I.S.N → Letter (V n ⊕ V n)),
        (I.S.D G).Possible ω' → t ≤ len →
        s(z, y) ∈ conE M I.S (cst (ru I.S.m) RS.init (I.wd s' (I.S.words ω' r)) t) →
        ((.inl z : V n ⊕ V n) ∈ (cst (ru I.S.m) RS.init (I.wd s' (I.S.words ω' r)) t).early ∨
          (.inl z : V n ⊕ V n) ∈ (cst (ru I.S.m) RS.init (I.wd s' (I.S.words ω' r)) t).late) ∧
        (IsEvenV z ↔ s' = true) ∧ I.S.lv (.inl z) = r := by
      intro s' r t ω' p' tle me
      have inR' := I.conE_sub p' s' r t tle me
      obtain ⟨-, -, w, we, wh, wa⟩ := mem_filter.1 me
      have wz : w = z := by
        by_contra c3
        have es : s(z, y) = s(z, w) := (Sym2.mem_and_mem_iff (Ne.symm c3)).1 ⟨Sym2.mem_mk_left _ _, we⟩
        have fe := supp_free hD ((I.sel_ok p').1 inR')
        rw [es] at fe
        exact holes_indep hD fe zh wh
      rw [wz] at wa
      have wa' := mem_union.1 wa
      obtain ⟨u, hu, ut, an⟩ := ann_pos I.S.m _ _ _ wa'
      have eu : I.S.Early u ∨ True := Or.inr trivial
      obtain ⟨c5, -, -, -, ann⟩ := trace (I.fam s' r) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s' r)
        (I.pr_words p' s' r)
      obtain ⟨⟨q, ip, -⟩, -⟩ := ann u hu (.inl z) an
      rw [(I.fam s' r).isP_eq, famF_isP, I.isP_inl] at ip
      have qv := (I.fam s' r).qpos _ _ q
      have l : I.S.lv (.inl z) = r := by
        by_contra c'
        have : (I.famF s' r).q (.inl z) = 0 := by
          cases s' <;> exact if_neg c'
        rw [this] at qv
        exact lt_irrefl _ qv
      refine ⟨wa', ?_, l⟩
      cases s' <;> simp at ip <;> simp [ip]
    have hy' := hy
    rw [hK0] at hy'
    unfold tK at hy'
    simp only [mem_union] at hy'
    rcases hy' with ((hy' | hy') | hy') | hy'
    · exact absurd hy' (noM z zh y)
    · rw [F0] at hy'
      obtain ⟨-, side, l⟩ := witness (!s) rf _ ω0 p0 (tl tf) hy'
      exact Or.inl ⟨l, side⟩
    · have hy2 := hy'
      rw [M0] at hy'
      obtain ⟨wa, side, l⟩ := witness s r₀ _ ω0 p0 (tl t₀) hy'
      rw [← M0] at wa
      exact Or.inr (Or.inl ⟨l, side, wa⟩)
    · refine Or.inr (Or.inr ?_)
      have key : ∀ ρ ρ' : Fin I.S.R, s(z, y) ∈ midE I.S ω ρ ρ' →
          ρ < I.S.lv (.inl z) ∧ I.S.lv (.inl z) < ρ' := by
        intro ρ ρ' me
        obtain ⟨-, q, a1, a2, j, -, lj, pn, pj⟩ := mem_filter.1 me
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 pn
        have : (.inl z : V n ⊕ V n) ∈ I.S.F.pe j := by
          rw [pj]; exact Sym2.mem_map.2 ⟨z, Sym2.mem_mk_left _ _, rfl⟩
        rw [I.S.F.pe_of hv] at this
        have l : I.S.lv (.inl z) = q := by
          rcases Sym2.mem_iff.1 this with c3 | c3
          · rw [c3]; exact lj
          · rw [c3, ← I.S.hlv j v hv]; exact lj
        rw [l]; exact ⟨a1, a2⟩
      unfold Btw
      revert hy'
      cases s
      · exact fun hy' => Or.inl (key _ _ hy')
      · exact fun hy' => Or.inr (key _ _ hy')
  -- the path lies in the second graph
  have pK1 : ∀ e ∈ p'.edges, e ∈ (edgeGraph H1).edgeSet := by
    intro e he
    have me := p'.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ v w =>
      rw [mem_edgeSet] at me ⊢
      obtain ⟨mK, ne⟩ := (adj _ _ _).1 me
      refine (adj _ _ _).2 ⟨?_, ne⟩
      have vb : b₀ ∉ s(v, w) := by
        intro c3
        rcases Sym2.mem_iff.1 c3 with c4 | c4
        · exact pp.2 (c4 ▸ p'.fst_mem_support_of_mem_edges he)
        · exact pp.2 (c4 ▸ p'.snd_mem_support_of_mem_edges he)
      have mK' := mK
      rw [hK0] at mK'
      unfold tK at mK'
      simp only [mem_union] at mK'
      rcases mK' with ((mK' | mK') | mK') | mK'
      · exact mem_union_left _ mK'
      · exact K1H (by rw [hK1]; unfold tK; exact mem_union_left _ (mem_union_left _ (mem_union_right _ mK')))
      swap
      · -- the blocks between
        have big : cond s (midE I.S ω r₀ rf) (midE I.S ω rf r₀) ⊆ cond s (midE I.S ω r₁ rf) (midE I.S ω rf r₁) := by
          intro e' he'
          rcases far10 with e1 | far
          · rw [e1]; exact he'
          cases s
          · obtain ⟨-, q, a1, a2, rest⟩ := mem_filter.1 he'
            exact mem_filter.2 ⟨mem_univ _, q, a1, lt_trans a2 far, rest⟩
          · obtain ⟨-, q, a1, a2, rest⟩ := mem_filter.1 he'
            exact mem_filter.2 ⟨mem_univ _, q, lt_trans far a1, a2, rest⟩
        exact K1H (by rw [hK1]; unfold tK; exact mem_union_right _ (big mK'))
      · -- a contact of a hole announced before `t₀`
        rw [M0] at mK'
        have inR0 := I.conE_sub p0 s r₀ _ (tl t₀) mK'
        obtain ⟨-, ⟨j, pres, pj⟩, z, ze, zh, za⟩ := mem_filter.1 mK'
        have zb : z ≠ b₀ := fun c3 => vb (c3 ▸ ze)
        obtain ⟨u, hu, ut, an⟩ := ann_pos I.S.m _ _ _ (mem_union.1 za)
        have utt : u < t₀.val := by
          rcases Nat.lt_succ_iff_lt_or_eq.1 ut with c3 | c3
          · exact c3
          · exfalso
            have : (⟨u, hu⟩ : Fin len) = t₀ := Fin.ext c3
            have an' : annOf (I.wd s (I.S.words ω0 r₀) t₀) = some (.inl z) := this ▸ an
            exact zb (Sum.inl_injective (Option.some.inj (an'.symm.trans em0')))
        have u0 : u ≠ 0 := by
          intro c3
          obtain ⟨c5, -, -, -, ann⟩ := trace (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀)
            (I.pr_words p0 s r₀)
          have p3 := rk_pos_of_rp (I.fam s r₀) I.S.es I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.pr_words p0 s r₀) ⟨u, hu⟩
          unfold rk at p3
          rw [if_pos c3] at p3
          split at p3
          · rename_i c6 hl
            exact absurd (an.symm.trans (congrArg annOf hl)) (by simp [annOf])
          · exact lt_irrefl _ p3
        -- `j` is `z` or a child of `z`
        have kj : j = .inl z ∨ (I.famF s r₀).par j = some (.inl z) := by
          have sj : j ∈ fsel I.S.es I.S.m (I.wd s (I.S.words ω0 r₀)) :=
            mem_filter.2 ⟨mem_univ _, pres_mono (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀)
              (I.pr_words p0 s r₀) (t' := len) (tl t₀) le_rfl pres⟩
          obtain ⟨l, pn⟩ := I.sl_sub s r₀ (I.pr_words p0 s r₀) sj
          obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 pn
          have : (.inl z : V n ⊕ V n) ∈ I.S.F.pe j := by rw [pj]; exact Sym2.mem_map.2 ⟨z, ze, rfl⟩
          rw [I.S.F.pe_of hy] at this
          rcases Sym2.mem_iff.1 this with c3 | c3
          · exact Or.inl c3.symm
          · exact Or.inr (by rw [famF_par, if_pos l, hy, c3])
        have early0 := persist (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀) (I.pr_words p0 s r₀)
          (t := t₀.val + 1) hu an kj (by omega) (tl t₀) pres
        -- the same letters before `t₀` in the second configuration
        have ag : ∀ i : Fin len, i.val < t₀.val →
            I.wd s (I.S.words ω0 r₀) i = I.wd s (I.S.words ω1 r₀) i :=
          fun i hi => (am0 i hi).trans (ag10 i hi).symm
        have an1 : annOf (I.wd s (I.S.words ω1 r₀) ⟨u, hu⟩) = some (.inl z) := by
          exact (congrArg annOf (ag ⟨u, hu⟩ utt)).symm.trans an
        have pres1 : (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω1 r₀)) (u + 1)).s.pres j = some true := by
          rw [cst_congr (ru I.S.m) RS.init (w := I.wd s (I.S.words ω1 r₀)) (w' := I.wd s (I.S.words ω0 r₀))
            fun i hi => (ag i (by omega)).symm]
          exact early0
        rcases later with ⟨e1, le1⟩ | far
        · refine K1H ?_
          rw [hK1]
          unfold tK
          refine mem_union_left _ (mem_union_right _ ?_)
          rw [M1, e1]
          refine mem_filter.2 ⟨mem_univ _, ⟨j, ?_, pj⟩, z, ze, zh, mem_union.2 ?_⟩
          · exact pres_mono (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀) (I.pr_words p1 s r₀)
              (t' := t₁.val + 1) (by omega) (tl t₁) pres1
          · exact ann_mem I.S.m _ hu u0 an1 _ (by omega)
        · refine mem_union_right _ (I.midE_sub (ω := ω1) (cond s r₁ rf) (cond s rf r₁) ?_)
          have final := pres_mono (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀) (I.pr_words p1 s r₀)
            (t' := len) (tl ⟨u, hu⟩) le_rfl pres1
          have sj : j ∈ I.S.sl (I.wd s (I.S.words ω1 r₀)) := mem_filter.2 ⟨mem_univ _, final⟩
          obtain ⟨l, pn⟩ := I.sl_sub s r₀ (I.pr_words p1 s r₀) sj
          refine mem_filter.2 ⟨mem_univ _, r₀, ?_, ?_, j, ?_, l, pn, pj⟩
          · have := T0.side
            cases s
            exacts [this, far]
          · have := T0.side
            cases s
            exacts [far, this]
          · rw [← I.sl_words p1 s r₀]; exact sj
  -- the second test
  by_contra bne
  have bp : b₁ ∉ p'.support := by
    intro bp
    -- `b₁` has an edge of the path
    obtain ⟨y, hy⟩ : ∃ y, s(b₁, y) ∈ K0 := by
      have len0 : ¬ p'.Nil := fun c3 => s12 c3.eq
      obtain ⟨e, he, be⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil len0).1 bp
      obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 be
      have me := p'.edges_subset_edgeSet he
      rw [hy, mem_edgeSet] at me
      exact ⟨y, ((adj _ _ _).1 me).1⟩
    have b1r : cond s (r₁ < rf) (rf < r₁) := T1.side
    rcases holeEdge b₁ T1.hole y hy with ⟨l, -⟩ | ⟨l, -, wa⟩ | bt
    · rw [b1lv] at l
      exact rne T1.side l.symm
    · rw [b1lv] at l
      -- announced in the moving word of level `r₀ = r₁` before, or at, `t₀`
      have le1 : t₀.val ≤ t₁.val := by
        rcases later with ⟨-, le⟩ | far
        · exact le
        · rw [l] at far
          cases s
          exacts [absurd far (lt_irrefl _), absurd far (lt_irrefl _)]
      rw [M0] at wa
      obtain ⟨u, hu, ut, an⟩ := ann_pos I.S.m _ _ _ wa
      have utt : u < t₀.val := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 ut with c3 | c3
        · exact c3
        · exfalso
          have : (⟨u, hu⟩ : Fin len) = t₀ := Fin.ext c3
          have an' : annOf (I.wd s (I.S.words ω0 r₀) t₀) = some (.inl b₁) := this ▸ an
          exact bne (Sum.inl_injective (Option.some.inj (an'.symm.trans em0')))
      have an1 : annOf (I.wd s (I.S.words ω1 r₀) ⟨u, hu⟩) = some (.inl b₁) := by
        rw [ag10 ⟨u, hu⟩ utt, ← am0 ⟨u, hu⟩ utt]; exact an
      have em1'' : annOf (I.wd s (I.S.words ω1 r₀) t₁) = some (.inl b₁) := by rw [← l]; exact em1'
      exact once (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀) (I.pr_words p1 s r₀) hu (tl t₁)
        (lt_of_lt_of_le utt le1) an1 em1''
    · rw [b1lv] at bt
      unfold Btw at bt
      have s0 := T0.side
      have s1' := T1.side
      rcases far10 with e1 | far
      · rw [e1] at bt
        rcases bt with ⟨-, c3⟩ | ⟨c3, -⟩
        exacts [lt_irrefl _ c3, lt_irrefl _ c3]
      cases s
      · change rf < r₀ at s0
        change r₀ < r₁ at far
        rcases bt with ⟨-, c3⟩ | ⟨c3, c4⟩
        · exact lt_irrefl _ (lt_trans far c3)
        · exact lt_irrefl _ (lt_trans (lt_trans s0 c3) c4)
      · change r₀ < rf at s0
        change r₁ < r₀ at far
        rcases bt with ⟨c3, c4⟩ | ⟨c3, -⟩
        · exact lt_irrefl _ (lt_trans (lt_trans c4 s0) c3)
        · exact lt_irrefl _ (lt_trans far c3)
  -- the watching lemma on the graph
  have G2 := deg2 ω1 p1
  set p1w := p'.transfer (edgeGraph H1) pK1 with hp1w
  have supp1 : p1w.support = p'.support := p'.support_transfer pK1
  set c2w := c2'.mapLe (mono K1 H1 K1H) with hc2w
  have suppc : c2w.support = c2'.support := Walk.support_mapLe_eq_support _ _
  have res := watch_unique (G := edgeGraph H1) G2 (s₁ := s2) (s₂ := s1) (g := b₀) (g' := b₁) (p := p1w)
    (pp.1.transfer pK1) s12 (by rw [supp1]; exact pp.2) some1 only (c := c2w) (hc2.mapLe _)
    ⟨a, by rw [supp1]; exact ap, by rw [suppc]; exact ac2⟩ (by rw [suppc]; exact bc2) (by rw [supp1]; exact bp)
  exact bne res

/-! ### The relation `Gm` is watched -/

lemma pos_of_pR {ω} (h : (I.S.D G).Possible ω) : True := trivial

include I in
/-- A matching has one partner. -/
lemma partner {a b b' : V n} (h : s(a, b) ∈ M) (h' : s(a, b') ∈ M) : b = b' := by
  have le : deg M a ≤ 1 := I.hD.maximal.1.2 a
  have := card_le_one.1 le s(a, b) (mem_filter.2 ⟨h, Sym2.mem_mk_left _ _⟩) s(a, b')
    (mem_filter.2 ⟨h', Sym2.mem_mk_left _ _⟩)
  exact Sym2.congr_right.1 this

lemma covered_not_hole {a b : V n} (h : s(a, b) ∈ M) : a ∉ holes M ∧ b ∉ holes M := by
  have : ∀ v ∈ s(a, b), v ∉ holes M := by
    intro v hv c
    have m0 : deg M v = 0 := (mem_filter.1 c).2
    unfold deg at m0
    rw [card_eq_zero, filter_eq_empty_iff] at m0
    exact m0 h hv
  exact ⟨this a (Sym2.mem_mk_left _ _), this b (Sym2.mem_mk_right _ _)⟩

/-- **`Gm` satisfies what the interval theorem needs.** -/
theorem watched : I.S.Watched (Gm M I.S) := by
  classical
  have shape : ∀ ω i j h g, (h, g) ∈ Gm M I.S i j ω →
      ∃ r t r' t', I.ps true r t = i ∧ I.ps false r' t' = j ∧ I.S.Early t.val ∧ I.S.Early t'.val ∧ r < r' ∧
        0 < I.kr true r (I.wd true (I.S.words ω r)) t.val h ∧
        0 < I.kr false r' (I.wd false (I.S.words ω r')) t'.val g ∧ Bad M I.S ω r t.val r' t'.val h g :=
    fun ω i j h g m => (mem_Gm M I.S).1 m
  have uniq : ∀ s r t r' t', I.ps s r t = I.ps s r' t' → r = r' ∧ t = t' := by
    intro s r t r' t' e
    have := I.S.pos.injective e
    obtain ⟨a, b⟩ := Prod.mk.inj this
    refine ⟨a, ?_⟩
    cases s
    exacts [Sum.inl.inj b, Sum.inr.inj b]
  refine ⟨Gm_dep M I.S, Gm_mem M I.S, ?_, ?_⟩
  · intro ω hω i h _
    by_cases ex : ∃ j g, (h, g) ∈ Gm M I.S i j ω
    swap
    · refine ⟨.inl fun _ => false, fun j g m _ => absurd ⟨j, g, m⟩ ex⟩
    obtain ⟨j₁, g₁', m1⟩ := ex
    obtain ⟨rf, tf, r', t', hi, -, etf, -, -, fpos, -, z1, z2, a1, a2, kind⟩ := shape _ _ _ _ _ m1
    -- every successful letter comes from the same level and position of `i`
    have fixed : ∀ j g, (h, g) ∈ Gm M I.S i j ω → ∃ rm tm, I.ps false rm tm = j ∧ I.S.Early tm.val ∧ rf < rm ∧
        0 < I.kr false rm (I.wd false (I.S.words ω rm)) tm.val g ∧ Bad M I.S ω rf tf.val rm tm.val h g := by
      intro j g m
      obtain ⟨r, t, rm, tm, hi', hj, -, etm, lt, -, gpos, bad⟩ := shape _ _ _ _ _ m
      obtain ⟨e1, e2⟩ := uniq true r t rf tf (hi'.trans hi.symm)
      subst e1 e2
      exact ⟨rm, tm, hj, etm, lt, gpos, bad⟩
    rcases kind with ⟨a, b, e1, -, ab⟩ | ⟨a, ah, -, -, e1, -, -⟩
    · -- a special pair: the partner
      refine ⟨.inl b, fun j g m _ => ?_⟩
      obtain ⟨rm, tm, -, -, -, -, y1, y2, c1, c2, kind'⟩ := fixed j g m
      have ey : y1 = .inl a := Option.some.inj (c1.symm.trans (a1.trans (by rw [e1])))
      rcases kind' with ⟨a', b', e1', e2', ab'⟩ | ⟨a', ah', -, -, e1', -, -⟩
      · have : a' = a := Sum.inl_injective (e1'.symm.trans ey)
        rw [this] at ab'
        rw [c2, e2', I.partner ab ab']
      · have : a' = a := Sum.inl_injective (e1'.symm.trans ey)
        exact absurd (this ▸ ah') (covered_not_hole ab).1
    · -- a hole: the first successful test
      have fann : annOf h = some (.inl a) := a1.trans (by rw [e1])
      set Succ : Finset (Fin I.S.R × Fin I.S.H) := univ.filter fun p => ∃ g b,
        I.Test ω false rf tf h a p.1 p.2 g b with hSucc
      have test : ∀ j g, (h, g) ∈ Gm M I.S i j ω → ∃ rm tm b, I.ps false rm tm = j ∧ annOf g = some (.inl b) ∧
          I.Test ω false rf tf h a rm tm g b := by
        intro j g m
        obtain ⟨rm, tm, hj, etm, lt, gpos, y1, y2, c1, c2, kind'⟩ := fixed j g m
        have ey : y1 = .inl a := Option.some.inj (c1.symm.trans fann)
        rcases kind' with ⟨a', b', e1', -, ab'⟩ | ⟨a', -, b, bh, e1', e2', cyc⟩
        · have : a' = a := Sum.inl_injective (e1'.symm.trans ey)
          exact absurd (this ▸ (covered_not_hole ab').1) (not_not_intro ah)
        · have : a' = a := Sum.inl_injective (e1'.symm.trans ey)
          rw [this] at cyc
          have an : annOf g = some (.inl b) := by rw [c2, e2']
          exact ⟨rm, tm, b, hj, an, ⟨lt, etm, gpos, an, bh, cyc⟩⟩
      have ne : Succ.Nonempty := by
        obtain ⟨rm, tm, b, -, -, T⟩ := test j₁ g₁' m1
        exact ⟨(rm, tm), mem_filter.2 ⟨mem_univ _, _, _, T⟩⟩
      obtain ⟨p, pS, least⟩ := exists_min_image Succ (fun p => toLex (p.1, p.2)) ne
      obtain ⟨g₀, b₀, T0⟩ := (mem_filter.1 pS).2
      refine ⟨.inl b₀, fun j g m _ => ?_⟩
      obtain ⟨rm, tm, b, -, an, T1⟩ := test j g m
      have le := least (rm, tm) (mem_filter.2 ⟨mem_univ _, _, _, T1⟩)
      rw [Prod.Lex.le_iff] at le
      have later : (rm = p.1 ∧ p.2.val ≤ tm.val) ∨ p.1 < rm := by
        rcases le with c | ⟨c1, c2⟩
        · exact Or.inr c
        · exact Or.inl ⟨c1.symm, c2⟩
      rw [an, I.core hω false ah etf fpos fann T0 T1 later]
  · intro ω hω j g _
    by_cases ex : ∃ i h, (h, g) ∈ Gm M I.S i j ω
    swap
    · refine ⟨.inl fun _ => false, fun i h m _ => absurd ⟨i, h, m⟩ ex⟩
    obtain ⟨i₁, h₁', m1⟩ := ex
    obtain ⟨r', t', rf, tf, -, hj, -, etf, -, -, fpos, z1, z2, a1, a2, kind⟩ := shape _ _ _ _ _ m1
    have fixed : ∀ i h, (h, g) ∈ Gm M I.S i j ω → ∃ rm tm, I.ps true rm tm = i ∧ I.S.Early tm.val ∧ rm < rf ∧
        0 < I.kr true rm (I.wd true (I.S.words ω rm)) tm.val h ∧ Bad M I.S ω rm tm.val rf tf.val h g := by
      intro i h m
      obtain ⟨rm, tm, r, t, hi, hj', etm, -, lt, hpos, -, bad⟩ := shape _ _ _ _ _ m
      obtain ⟨e1, e2⟩ := uniq false r t rf tf (hj'.trans hj.symm)
      subst e1 e2
      exact ⟨rm, tm, hi, etm, lt, hpos, bad⟩
    rcases kind with ⟨a, b, -, e2, ab⟩ | ⟨-, -, b, bh, -, e2, -⟩
    · refine ⟨.inl a, fun i h m _ => ?_⟩
      obtain ⟨rm, tm, -, -, -, -, y1, y2, c1, c2, kind'⟩ := fixed i h m
      have ey : y2 = .inl b := Option.some.inj (c2.symm.trans (a2.trans (by rw [e2])))
      rcases kind' with ⟨a', b', e1', e2', ab'⟩ | ⟨-, -, b', bh', -, e2', -⟩
      · have : b' = b := Sum.inl_injective (e2'.symm.trans ey)
        rw [this, Sym2.eq_swap] at ab'
        rw [Sym2.eq_swap] at ab
        rw [c1, e1', I.partner ab ab']
      · have : b' = b := Sum.inl_injective (e2'.symm.trans ey)
        exact absurd (this ▸ bh') (covered_not_hole ab).2
    · have fann : annOf g = some (.inl b) := a2.trans (by rw [e2])
      set Succ : Finset (Fin I.S.R × Fin I.S.H) := univ.filter fun p => ∃ h a,
        I.Test ω true rf tf g b p.1 p.2 h a with hSucc
      have test : ∀ i h, (h, g) ∈ Gm M I.S i j ω → ∃ rm tm a, I.ps true rm tm = i ∧ annOf h = some (.inl a) ∧
          I.Test ω true rf tf g b rm tm h a := by
        intro i h m
        obtain ⟨rm, tm, hi, etm, lt, hpos, y1, y2, c1, c2, kind'⟩ := fixed i h m
        have ey : y2 = .inl b := Option.some.inj (c2.symm.trans fann)
        rcases kind' with ⟨a', b', -, e2', ab'⟩ | ⟨a, ah, b', -, e1', e2', cyc⟩
        · have : b' = b := Sum.inl_injective (e2'.symm.trans ey)
          exact absurd (this ▸ (covered_not_hole ab').2) (not_not_intro bh)
        · have : b' = b := Sum.inl_injective (e2'.symm.trans ey)
          rw [this] at cyc
          have an : annOf h = some (.inl a) := by rw [c1, e1']
          have cyc' : CycleThrough (I.tK ω true rf tf.val g rm tm.val h) b a := by
            obtain ⟨u, p, hp, m1', m2'⟩ := cyc
            have e : testK M I.S ω rm tm.val rf tf.val h g = I.tK ω true rf tf.val g rm tm.val h := by
              unfold testK tK stE stO midE
              rw [union_right_comm M]
              rfl
            exact e ▸ ⟨u, p, hp, m2', m1'⟩
          exact ⟨rm, tm, a, hi, an, ⟨lt, etm, hpos, an, ah, cyc'⟩⟩
      have ne : Succ.Nonempty := by
        obtain ⟨rm, tm, a, -, -, T⟩ := test i₁ h₁' m1
        exact ⟨(rm, tm), mem_filter.2 ⟨mem_univ _, _, _, T⟩⟩
      obtain ⟨p, pS, least⟩ := exists_min_image Succ
        (fun p => toLex (OrderDual.toDual p.1, p.2)) ne
      obtain ⟨g₀, b₀, T0⟩ := (mem_filter.1 pS).2
      refine ⟨.inl b₀, fun i h m _ => ?_⟩
      obtain ⟨rm, tm, a, -, an, T1⟩ := test i h m
      have le := least (rm, tm) (mem_filter.2 ⟨mem_univ _, _, _, T1⟩)
      rw [Prod.Lex.le_iff] at le
      have later : (rm = p.1 ∧ p.2.val ≤ tm.val) ∨ rm < p.1 := by
        rcases le with c | ⟨c1, c2⟩
        · exact Or.inr c
        · exact Or.inl ⟨(OrderDual.toDual.injective c1).symm, c2⟩
      rw [an, I.core hω true bh etf fpos fann T0 T1 later]

end Inst

end Combined.Draw
