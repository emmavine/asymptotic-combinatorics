module

public import RuskeySavage.Selection.Watching

@[expose] public section

/-!
# The tests of chords (third test, and the coverage part of the list proposition)

An oriented free edge `e = uv` (`Oriented`): `v` has the parity `s` of the words that are read, and either `u`
is a special end, or `u, v` are not special and `v` is covered. `ChordTest I u v s i ω` says that the letter at
the position `i` passes the test of `e`; the direction is increasing in the odd words (`s = false`) and
decreasing in the even words (`s = true`).

* `chordTest_dep`, `chordTest_pos`: a test reads only the positions already read; it concerns a nonzero early
  letter of the parity `s`, of a level strictly farther than `v`;
* `chordTest_one_edge`: a letter passes the test of at most one edge of a matching;
* `chordTest_danger`: along every possible configuration, the local probabilities of the successful letters add
  up to at most `m Δ 3 qb` (chord version of the watching lemma);
* `chordTest_cover`: every chord of `B` without late double is caught by a successful test.

Differences with the article: no fictitious copy of `e` is used in the watching argument.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SimpleGraph RuskeySavage Combined SForest

/-! ## Path components of a graph of degree at most two -/

section Paths

variable {α : Type*} [Fintype α] [DecidableEq α] {H : Finset (Sym2 α)}

lemma edgeGraph_adj {a b : α} : (edgeGraph H).Adj a b ↔ s(a, b) ∈ H ∧ a ≠ b := fromEdgeSet_adj _

lemma two_nbrs {z a b y : α} (h2 : deg H z ≤ 2) (ab : a ≠ b) (ha : s(z, a) ∈ H) (hb : s(z, b) ∈ H)
    (hy : s(z, y) ∈ H) : y = a ∨ y = b := by
  by_contra c
  push Not at c
  have sub : ({s(z, a), s(z, b), s(z, y)} : Finset (Sym2 α)) ⊆ H.filter fun e => z ∈ e := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    refine mem_filter.2 ?_
    rcases he with rfl | rfl | rfl
    exacts [⟨ha, Sym2.mem_mk_left _ _⟩, ⟨hb, Sym2.mem_mk_left _ _⟩, ⟨hy, Sym2.mem_mk_left _ _⟩]
  have three : ({s(z, a), s(z, b), s(z, y)} : Finset (Sym2 α)).card = 3 := by
    rw [card_insert_of_notMem, card_pair]
    · exact fun e => c.2 (Sym2.congr_right.1 e).symm
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => ab (Sym2.congr_right.1 e), fun e => c.1 (Sym2.congr_right.1 e).symm⟩
  have := card_le_card sub
  unfold deg at h2
  omega

lemma one_nbr {z a y : α} (h1 : deg H z ≤ 1) (ha : s(z, a) ∈ H) (hy : s(z, y) ∈ H) : y = a :=
  Sym2.congr_right.1 (card_le_one.1 h1 _ (mem_filter.2 ⟨hy, Sym2.mem_mk_left _ _⟩) _
    (mem_filter.2 ⟨ha, Sym2.mem_mk_left _ _⟩))

/-- The ends of the path component of `b` are determined. -/
lemma ends_of_comp (hl : IsLoopless H) (h2 : ∀ v, deg H v ≤ 2) {u v x b : α} (p : PathEnds H u v)
    (ub : Reach H u b) (dx : deg H x = 1) (bx : Reach H b x) : x = u ∨ x = v := by
  classical
  by_contra c
  push Not at c
  obtain ⟨uv, du, dv, ruv⟩ := p
  have bu : Reach H b u := ub.symm
  have sum := comp_rr_le hl h2 b
  have sub : ({u, v, x} : Finset α) ⊆ univ.filter (fun y => Reach H b y) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases hy with rfl | rfl | rfl
    exacts [bu, bu.trans ruv, bx]
  have le := sum_le_sum_of_subset (f := fun y => ForestPieces.rr H y) sub
  rw [sum_insert, sum_pair (Ne.symm c.2)] at le
  · unfold ForestPieces.rr at le sum
    omega
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨uv, Ne.symm c.1⟩

/-- A vertex of a path component which is not an end has degree two. -/
lemma deg_two_of_inner (hl : IsLoopless H) (h2 : ∀ v, deg H v ≤ 2) {u v x : α} (p : PathEnds H u v)
    (ux : Reach H u x) (xu : x ≠ u) (xv : x ≠ v) : deg H x = 2 := by
  have pos : 0 < deg H x := by
    obtain ⟨w⟩ := ux.symm
    cases w with
    | nil => exact absurd rfl xu
    | cons h w =>
      exact card_pos.2 ⟨_, mem_filter.2 ⟨(edgeGraph_adj.1 h).1, Sym2.mem_mk_left _ _⟩⟩
  have not1 : deg H x ≠ 1 := fun d => by
    rcases ends_of_comp hl h2 p ux d (SimpleGraph.Reachable.refl x : Reach H x x) with c | c
    exacts [xu c, xv c]
  have := h2 x
  omega

end Paths

/-! ## The tests -/

variable {n : ℕ} {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))}

/-- The orientation of a free edge; it does not depend on the draw. -/
structure Oriented (M : Finset (Sym2 (V n))) (k : V n → ℝ) (u v : V n) (s : Bool) : Prop where
  free : s(u, v) ∈ freeE M
  hv : IsEvenV v ↔ s = true
  hu : IsEvenV u ↔ s = false
  kind : u ∈ specialEnds M k ∨ (u ∉ specialEnds M k ∧ v ∉ specialEnds M k ∧ v ∉ holes M)

lemma exists_oriented (I : Inst B₀ M o k x Y BB) {e : Sym2 (V n)} (he : e ∈ freeE M) :
    ∃ u v s, e = s(u, v) ∧ Oriented M k u v s := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    have adj : (Q n).Adj a b := (mem_edgeSet _).1 (mem_freeE.1 he).1
    have sg := Combined.sgn_adj ((mem_freeE.1 he).1)
    have par : IsEvenV a ↔ ¬ IsEvenV b := by
      unfold sgn at sg
      by_cases p : IsEvenV a <;> by_cases q : IsEvenV b
      · rw [if_pos p, if_pos q] at sg; norm_num at sg
      · exact ⟨fun _ => q, fun _ => p⟩
      · exact ⟨fun c => absurd c p, fun c => absurd q c⟩
      · rw [if_neg p, if_neg q] at sg; norm_num at sg
    have make : ∀ u v : V n, s(u, v) = s(a, b) → (IsEvenV u ↔ ¬ IsEvenV v) →
        (u ∈ specialEnds M k ∨ (u ∉ specialEnds M k ∧ v ∉ specialEnds M k ∧ v ∉ holes M)) →
        ∃ u v s, s(a, b) = s(u, v) ∧ Oriented M k u v s := by
      intro u v e pa kind
      refine ⟨u, v, decide (IsEvenV v), e.symm, e ▸ he, by simp, ?_, kind⟩
      rw [pa]; simp
    by_cases sa : a ∈ specialEnds M k
    · exact make a b rfl par (Or.inl sa)
    have par' : IsEvenV b ↔ ¬ IsEvenV a := by
      rw [par, not_not]
    by_cases sb : b ∈ specialEnds M k
    · exact make b a Sym2.eq_swap par' (Or.inl sb)
    have cov : a ∉ holes M ∨ b ∉ holes M := by
      by_contra c
      push Not at c
      exact holes_indep I.hD he c.1 c.2
    rcases cov with c | c
    · exact make b a Sym2.eq_swap par' (Or.inr ⟨sb, sa, c⟩)
    · exact make a b rfl par (Or.inr ⟨sa, sb, c⟩)

namespace Inst

variable (I : Inst B₀ M o k x Y BB)

/-- The level `r` is strictly beyond the level `rv`, in the direction of the reading. -/
def Farther (s : Bool) (r rv : Fin I.S.R) : Prop := cond s (r < rv) (rv < r)

open Classical in
/-- The selection of the levels already read. -/
noncomputable def befE (ω : Fin I.S.N → Letter (V n ⊕ V n)) (s : Bool) (r : Fin I.S.R) :
    Finset (Sym2 (V n)) :=
  univ.filter fun e => ∃ ρ, I.Farther s r ρ ∧ ∃ j ∈ I.S.sl (I.S.words ω ρ).1,
    I.S.lv j = ρ ∧ I.S.F.par j ≠ none ∧ I.S.F.pe j = Sym2.map Sum.inl e

lemma mem_befE {ω : Fin I.S.N → Letter (V n ⊕ V n)} {s : Bool} {r : Fin I.S.R} {e : Sym2 (V n)} :
    e ∈ I.befE ω s r ↔ ∃ ρ, I.Farther s r ρ ∧ ∃ j ∈ I.S.sl (I.S.words ω ρ).1,
      I.S.lv j = ρ ∧ I.S.F.par j ≠ none ∧ I.S.F.pe j = Sym2.map Sum.inl e := by
  classical
  simp [befE]

/-- The test graph of chords. -/
noncomputable def cK (ω : Fin I.S.N → Letter (V n ⊕ V n)) (s : Bool) (r : Fin I.S.R) (t : ℕ)
    (g : Letter (V n ⊕ V n)) : Finset (Sym2 (V n)) :=
  M ∪ conE M I.S (ru I.S.m t (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω r)) t) g) ∪ I.befE ω s r

/-- The letter `g`, announcing `b`, closes the edge `uv`. -/
structure Hit (u v : V n) (ω : Fin I.S.N → Letter (V n ⊕ V n)) (s : Bool) (r : Fin I.S.R) (t : ℕ)
    (g : Letter (V n ⊕ V n)) (b : V n) : Prop where
  ann : annOf g = some (.inl b)
  spec : u ∈ specialEnds M k → s(u, b) ∈ M
  path : u ∉ specialEnds M k → b ∈ holes M ∧ IsLoopless (I.cK ω s r t g) ∧
    (∀ z, deg (I.cK ω s r t g) z ≤ 2) ∧ PathEnds (I.cK ω s r t g) u v ∧ Reach (I.cK ω s r t g) u b

/-- The test of the letter `g` at the position `t` of the word of parity `s` of the level `r`. -/
def CT (u v : V n) (ω : Fin I.S.N → Letter (V n ⊕ V n)) (s : Bool) (r : Fin I.S.R) (t : Fin I.S.H)
    (g : Letter (V n ⊕ V n)) : Prop :=
  I.S.Early t.val ∧ I.Farther s r (I.S.lv (.inl v)) ∧
    0 < I.kr s r (I.wd s (I.S.words ω r)) t.val g ∧ ∃ b, I.Hit u v ω s r t.val g b

/-- **The test of the edge `uv` at the position `i`.** -/
def ChordTest (u v : V n) (s : Bool) (i : Fin I.S.N) (ω : Fin I.S.N → Letter (V n ⊕ V n)) : Prop :=
  ∃ r t, I.ps s r t = i ∧ I.CT u v ω s r t (ω i)

lemma ps_inj {s s' : Bool} {r r' : Fin I.S.R} {t t' : Fin I.S.H} (e : I.ps s r t = I.ps s' r' t') :
    s = s' ∧ r = r' ∧ t = t' := by
  obtain ⟨a, b⟩ := Prod.mk.inj (I.S.pos.injective e)
  cases s <;> cases s'
  · exact ⟨rfl, a, Sum.inl.inj b⟩
  · exact absurd b Sum.inl_ne_inr
  · exact absurd b Sum.inr_ne_inl
  · exact ⟨rfl, a, Sum.inr.inj b⟩

lemma chordTest_at (u v : V n) (s : Bool) (r : Fin I.S.R) (t : Fin I.S.H) (ω) :
    I.ChordTest u v s (I.ps s r t) ω ↔ I.CT u v ω s r t (ω (I.ps s r t)) := by
  constructor
  · rintro ⟨r', t', e, h⟩
    obtain ⟨-, a, b⟩ := I.ps_inj e
    subst a b
    exact h
  · exact fun h => ⟨r, t, rfl, h⟩

/-! ### What a test reads -/

/-- `CT` depends on the positions of the strict past only. -/
lemma CT_congr (u v : V n) {ω ω' : Fin I.S.N → Letter (V n ⊕ V n)} (s : Bool) (r : Fin I.S.R)
    (t : Fin I.S.H) (g : Letter (V n ⊕ V n))
    (hw : ∀ i : Fin I.S.H, i.val < t.val → I.wd s (I.S.words ω r) i = I.wd s (I.S.words ω' r) i)
    (hb : ∀ ρ, I.Farther s r ρ → I.S.words ω ρ = I.S.words ω' ρ) :
    I.CT u v ω s r t g ↔ I.CT u v ω' s r t g := by
  have c := cst_congr (ru I.S.m) RS.init (t := t.val) hw
  have b : I.befE ω s r = I.befE ω' s r := by
    ext e
    rw [I.mem_befE, I.mem_befE]
    refine exists_congr fun ρ => and_congr_right fun f => ?_
    rw [hb ρ f]
  have K : I.cK ω s r t.val g = I.cK ω' s r t.val g := by unfold cK; rw [c, b]
  have kr : I.kr s r (I.wd s (I.S.words ω r)) t.val g = I.kr s r (I.wd s (I.S.words ω' r)) t.val g := by
    unfold kr; rw [c]
  have hit : ∀ z, I.Hit u v ω s r t.val g z ↔ I.Hit u v ω' s r t.val g z := fun z =>
    ⟨fun h => ⟨h.ann, h.spec, fun su => by rw [← K]; exact h.path su⟩,
      fun h => ⟨h.ann, h.spec, fun su => by rw [K]; exact h.path su⟩⟩
  unfold CT
  rw [kr]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => exists_congr hit

/-- The positions read before `i`, `i` excluded. -/
lemma CT_dep (u v : V n) (s : Bool) (r : Fin I.S.R) (t : Fin I.S.H) (g : Letter (V n ⊕ V n)) {ω ω'}
    (ag : ∀ p : Fin I.S.N, cond s ((I.ps s r t).val < p.val) (p.val < (I.ps s r t).val) → ω p = ω' p) :
    I.CT u v ω s r t g ↔ I.CT u v ω' s r t g := by
  have H0 := I.S.H_pos
  have big : ∀ a b : Fin I.S.R, a < b → (I.S.H + I.S.H) * a.val + (I.S.H + I.S.H) ≤ (I.S.H + I.S.H) * b.val := by
    intro a b c
    have := Nat.mul_le_mul_left (I.S.H + I.S.H) (Nat.succ_le_of_lt (show a.val < b.val from c))
    rwa [Nat.mul_succ] at this
  have tl := t.isLt
  refine I.CT_congr u v s r t g (fun i hi => ?_) (fun ρ f => ?_)
  · have il := i.isLt
    cases s
    · change ω (I.S.pos (r, Sum.inl i)) = ω' (I.S.pos (r, Sum.inl i))
      refine ag _ ?_
      change (I.S.pos (r, Sum.inl i)).val < (I.S.pos (r, Sum.inl t)).val
      rw [I.S.pos_inl, I.S.pos_inl]; omega
    · change ω (I.S.pos (r, Sum.inr i)) = ω' (I.S.pos (r, Sum.inr i))
      refine ag _ ?_
      change (I.S.pos (r, Sum.inr t)).val < (I.S.pos (r, Sum.inr i)).val
      rw [I.S.pos_inr, I.S.pos_inr]; omega
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    all_goals
      have il := i.isLt
      cases s
    · change ρ < r at f
      have := big ρ r f
      refine ag _ ?_
      change (I.S.pos (ρ, Sum.inl i)).val < (I.S.pos (r, Sum.inl t)).val
      rw [I.S.pos_inl, I.S.pos_inl]; omega
    · change r < ρ at f
      have := big r ρ f
      refine ag _ ?_
      change (I.S.pos (r, Sum.inr t)).val < (I.S.pos (ρ, Sum.inl i)).val
      rw [I.S.pos_inl, I.S.pos_inr]; omega
    · change ρ < r at f
      have := big ρ r f
      refine ag _ ?_
      change (I.S.pos (ρ, Sum.inr i)).val < (I.S.pos (r, Sum.inl t)).val
      rw [I.S.pos_inr, I.S.pos_inl]; omega
    · change r < ρ at f
      have := big r ρ f
      refine ag _ ?_
      change (I.S.pos (r, Sum.inr t)).val < (I.S.pos (ρ, Sum.inr i)).val
      rw [I.S.pos_inr, I.S.pos_inr]; omega

/-- The odd test reads a prefix of the positions, the even one a suffix. -/
theorem chordTest_dep (u v : V n) (s : Bool) (i : Fin I.S.N) :
    Dep (cond s (ivl i.val I.S.N) (ivl 0 (i.val + 1))) (I.ChordTest u v s i) := by
  intro ω ω' ag
  refine propext (exists_congr fun r => exists_congr fun t => and_congr_right fun e => ?_)
  have self : ω i = ω' i := by
    refine ag i ?_
    cases s
    · exact mem_filter.2 ⟨mem_univ _, Nat.zero_le _, Nat.lt_succ_self _⟩
    · exact mem_filter.2 ⟨mem_univ _, le_rfl, i.isLt⟩
  rw [self]
  refine I.CT_dep u v s r t _ fun p hp => ag p ?_
  rw [e] at hp
  cases s
  · change p.val < i.val at hp
    exact mem_filter.2 ⟨mem_univ _, Nat.zero_le _, Nat.lt_succ_of_lt hp⟩
  · change i.val < p.val at hp
    exact mem_filter.2 ⟨mem_univ _, hp.le, p.isLt⟩

/-- A successful letter is nonzero and early, of parity `s`, and of a level strictly beyond `v`. -/
theorem chordTest_pos {u v : V n} {s : Bool} {i : Fin I.S.N} {ω} (h : I.ChordTest u v s i ω)
    (G : Fin I.S.N → Fin I.S.N → (Fin I.S.N → Letter (V n ⊕ V n)) →
      Finset (Letter (V n ⊕ V n) × Letter (V n ⊕ V n))) :
    ω i ≠ 0 ∧ cond s ((I.S.D G).isE i) ((I.S.D G).isO i) ∧
      cond s (I.S.blk i < (I.S.lv (.inl v)).val) ((I.S.lv (.inl v)).val < I.S.blk i) := by
  obtain ⟨r, t, e, et, far, -, b, hit⟩ := h
  refine ⟨fun c => ?_, ?_, ?_⟩
  · have := hit.ann
    rw [c] at this
    exact Option.some_ne_none _ this.symm
  · cases s
    exacts [⟨r, t, e, et⟩, ⟨r, t, e, et⟩]
  · have bl : I.S.blk i = r.val := by rw [← e]; exact I.S.blk_pos _ _
    rw [bl]
    cases s
    exacts [far, far]

/-! ### One edge per letter -/

/-- **A letter passes the test of at most one edge of a matching.** -/
theorem chordTest_one_edge {L : Finset (Sym2 (V n))} (hL : ∀ z, deg L z ≤ 1) {u v u' v' : V n}
    {s : Bool} (e : s(u, v) ∈ L) (e' : s(u', v') ∈ L) (or : Oriented M k u v s)
    (or' : Oriented M k u' v' s) {i : Fin I.S.N} {ω} (h : I.ChordTest u v s i ω)
    (h' : I.ChordTest u' v' s i ω) : s(u, v) = s(u', v') := by
  obtain ⟨r, t, p, -, -, -, b, hit⟩ := h
  obtain ⟨r', t', p', -, -, -, b', hit'⟩ := h'
  obtain ⟨-, a, c⟩ := I.ps_inj (p.trans p'.symm)
  subst a c
  have bb : b = b' := Sum.inl_injective (Option.some.inj (hit.ann.symm.trans hit'.ann))
  subst bb
  have share : ∀ z, z ∈ s(u, v) → z ∈ s(u', v') → s(u, v) = s(u', v') := fun z a1 a2 =>
    card_le_one.1 (hL z) _ (mem_filter.2 ⟨e, a1⟩) _ (mem_filter.2 ⟨e', a2⟩)
  by_cases su : u ∈ specialEnds M k
  · by_cases su' : u' ∈ specialEnds M k
    · have m1 := hit.spec su
      have m2 := hit'.spec su'
      rw [Sym2.eq_swap] at m1 m2
      have := I.partner m1 m2
      exact share u (Sym2.mem_mk_left _ _) (this ▸ Sym2.mem_mk_left _ _)
    · exact absurd (hit'.path su').1 (covered_not_hole (hit.spec su)).2
  · by_cases su' : u' ∈ specialEnds M k
    · exact absurd (hit.path su).1 (covered_not_hole (hit'.spec su')).2
    · obtain ⟨-, hl, h2, pe, rb⟩ := hit.path su
      obtain ⟨-, -, -, pe', rb'⟩ := hit'.path su'
      have at' : deg (I.cK ω s r t.val (ω i)) u' = 1 := pe'.2.1
      have bu' : Reach (I.cK ω s r t.val (ω i)) b u' := rb'.symm
      rcases ends_of_comp hl h2 pe rb at' bu' with c | c
      · exact share u (Sym2.mem_mk_left _ _) (c ▸ Sym2.mem_mk_left _ _)
      · exact share v (Sym2.mem_mk_right _ _) (c ▸ Sym2.mem_mk_left _ _)

/-! ### Facts on the words -/

variable {G : Fin I.S.N → Fin I.S.N → (Fin I.S.N → Letter (V n ⊕ V n)) →
  Finset (Letter (V n ⊕ V n) × Letter (V n ⊕ V n))}

/-- Parity and level of an announced vertex. -/
lemma announced_level {ω} (h : (I.S.D G).Possible ω) (s : Bool) (r : Fin I.S.R) {t : ℕ}
    (tl : t < rlen I.S.es I.S.m) {z : V n} (an : annOf (I.wd s (I.S.words ω r) ⟨t, tl⟩) = some (.inl z)) :
    (IsEvenV z ↔ s = true) ∧ I.S.lv (.inl z) = r := by
  obtain ⟨c, -, -, -, ann⟩ := trace (I.fam s r) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r) (I.pr_words h s r)
  obtain ⟨⟨q, ip, -⟩, -⟩ := ann t tl (.inl z) an
  rw [(I.fam s r).isP_eq, famF_isP, I.isP_inl] at ip
  have qv := (I.fam s r).qpos _ _ q
  have l : I.S.lv (.inl z) = r := by
    by_contra c'
    have : (I.famF s r).q (.inl z) = 0 := by
      cases s <;> exact if_neg c'
    rw [this] at qv
    exact lt_irrefl _ qv
  refine ⟨?_, l⟩
  cases s <;> simp at ip <;> simp [ip]

/-- A possible configuration with a chosen letter in one level, after the same past. -/
lemma complete_one {ω} (h : (I.S.D G).Possible ω) (s : Bool) (r : Fin I.S.R) (t : Fin I.S.H)
    (g : Letter (V n ⊕ V n)) (hg : 0 < I.kr s r (I.wd s (I.S.words ω r)) t.val g) :
    ∃ ω', (I.S.D G).Possible ω' ∧ (∀ ρ, ρ ≠ r → I.S.words ω' ρ = I.S.words ω ρ) ∧
      (∀ u : Fin I.S.H, u.val < t.val → I.wd s (I.S.words ω' r) u = I.wd s (I.S.words ω r) u) ∧
      I.wd s (I.S.words ω' r) t = g := by
  obtain ⟨z, pz, az, ez⟩ := I.complete_block h s r t g hg
  set ω' := I.S.glue (Function.update (I.S.words ω) r z) with hω'
  have words : I.S.words ω' = Function.update (I.S.words ω) r z := I.S.wordsEquiv.right_inv _
  have wr : I.S.words ω' r = z := by rw [words, Function.update_self]
  have other : ∀ ρ, ρ ≠ r → I.S.words ω' ρ = I.S.words ω ρ := fun ρ a => by
    rw [words, Function.update_of_ne a]
  have pb : ∀ ρ, 0 < I.S.Pb ρ (I.S.words ω' ρ) := by
    intro ρ
    by_cases a : ρ = r
    · subst a; rw [wr]; exact pz
    rw [other ρ a]
    obtain ⟨p, q, c⟩ := I.S.possible_words G h ρ
    unfold Setup.Pb
    rw [if_pos c, mul_one]
    exact div_pos (mul_pos p q) (lt_of_lt_of_le p (I.S.Po_le_Wr ρ _))
  have Pi : 0 < I.S.Pi ω' := prod_pos fun ρ _ => pb ρ
  refine ⟨ω', fun i => lt_of_lt_of_le Pi (self_le_marg _ I.S.Pi_nonneg _), other, ?_, ?_⟩
  · rw [wr]; exact az
  · rw [wr]; exact ez

/-- **The two contacts of an announced hole.** -/
lemma two_contacts {ω} (h : (I.S.D G).Possible ω) (s : Bool) (r : Fin I.S.R) (t : Fin I.S.H) {z : V n}
    (an : annOf (I.wd s (I.S.words ω r) t) = some (.inl z)) (zh : z ∈ holes M) :
    ∃ d j₁ j₂ : V n ⊕ V n, ∃ y₁ y₂ : V n, y₁ ≠ y₂ ∧ (I.famF s r).par d = some (.inl z) ∧
      d ∈ I.S.sl (I.wd s (I.S.words ω r)) ∧ (j₁ = .inl z ∨ j₁ = d) ∧ (j₂ = .inl z ∨ j₂ = d) ∧
      (∀ j, (j = .inl z ∨ j = d) → j = j₁ ∨ j = j₂) ∧
      I.S.F.pe j₁ = Sym2.map Sum.inl s(z, y₁) ∧ I.S.F.pe j₂ = Sym2.map Sum.inl s(z, y₂) ∧
      s(z, y₁) ∈ realG I.S ω ∧ s(z, y₂) ∈ realG I.S ω ∧
      s(z, y₁) ∈ conE M I.S (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω r)) (t.val + 1)) ∧
      s(z, y₂) ∈ conE M I.S (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω r)) (t.val + 1)) := by
  classical
  set a := I.wd s (I.S.words ω r) with ha
  have pa : 0 < I.pr s r a := by rw [ha]; exact I.pr_words h s r
  have tl : t.val < rlen I.S.es I.S.m := t.isLt
  obtain ⟨-, lz⟩ := I.announced_level h s r tl (ha ▸ an)
  have t0 : t.val ≠ 0 := by
    intro c0
    have p := rk_pos_of_rp (I.fam s r) I.S.es I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 pa ⟨t.val, tl⟩
    unfold rk at p
    rw [if_pos c0] at p
    split at p
    · rename_i c hl
      exact absurd (an.symm.trans (congrArg annOf hl)) (by simp [annOf])
    · exact lt_irrefl _ p
  -- the announcement is in the final sets
  have inF : (.inl z : V n ⊕ V n) ∈ fann I.S.es I.S.m a :=
    mem_union.2 (ann_mem I.S.m a tl t0 an (rlen I.S.es I.S.m) tl)
  obtain ⟨c, P, C, hw, ts, ds⟩ := support (I.fam s r) I.S.m I.S.Δ (I.famO s r) I.S.Δ0 I.S.Δ1 pa
  obtain ⟨-, -, tv, d, pd, td, -⟩ := Setup.double_edges (I.fam s r) c P C hw (v := .inl z) (by rw [ds]; exact inF)
  have sz : (.inl z : V n ⊕ V n) ∈ I.S.sl a := by
    have e : I.S.sl a = ((I.fam s r).G c).takenSet P C := ts.symm
    rw [e]; exact tv
  have sd : d ∈ I.S.sl a := by
    have e : I.S.sl a = ((I.fam s r).G c).takenSet P C := ts.symm
    rw [e]; exact td
  obtain ⟨lzs, pz⟩ := I.sl_sub s r pa sz
  obtain ⟨ld, pdn⟩ := I.sl_sub s r pa sd
  have pd' : I.S.F.par d = some (.inl z) := by
    have := pd
    rw [famF_par, if_pos ld] at this
    exact this
  -- `z` is not special: both edges are edges of the cube
  have nsp : ¬ 0 < specS M k x z := by
    intro c0
    have sp : z ∈ specialEnds M k := by
      by_contra c1
      unfold specS at c0
      rw [if_neg c1] at c0
      exact lt_irrefl _ c0
    obtain ⟨-, a0, b0, ab, -, -, -, e0⟩ := mem_filter.1 sp
    rcases e0 with e0 | e0
    · rw [e0] at zh; exact (covered_not_hole ab).1 zh
    · rw [e0] at zh; exact (covered_not_hole ab).2 zh
  have other : ∀ j, I.S.F.par j ≠ none → (.inl z : V n ⊕ V n) ∈ I.S.F.pe j →
      (j = .inl z ∨ I.S.F.par j = some (.inl z)) → ∃ y, I.S.F.pe j = Sym2.map Sum.inl s(z, y) := by
    intro j pj m kind
    rcases kind with c0 | c0
    · subst c0
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 pj
      have hy' : Aug.par I.F (specS M k x) (.inl z) = some y := by rw [← I.Par]; exact hy
      rcases y with y | y
      · refine ⟨y, ?_⟩
        rw [I.S.F.pe_of hy]
        rfl
      · exact absurd ((Aug.par_inl_inr _ _).1 hy').2.1 (by
          rw [← ((Aug.par_inl_inr _ _).1 hy').1]; exact nsp)
    · have c1 : Aug.par I.F (specS M k x) j = some (.inl z) := by rw [← I.Par]; exact c0
      rcases j with y | y
      · refine ⟨y, ?_⟩
        rw [I.S.F.pe_of c0, Sym2.eq_swap]
        rfl
      · obtain ⟨e1, sp, -⟩ := (Aug.par_inr _ _).1 c1
        rw [← Sum.inl_injective e1] at sp
        exact absurd sp nsp
  have dne : d ≠ .inl z := by
    intro c0
    have := (I.famF s r).depth_par d (.inl z) pd
    rw [c0] at this
    omega
  have mz : (.inl z : V n ⊕ V n) ∈ I.S.F.pe (.inl z) := by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 pz
    rw [I.S.F.pe_of hy]; exact Sym2.mem_mk_left _ _
  have md : (.inl z : V n ⊕ V n) ∈ I.S.F.pe d := by
    rw [I.S.F.pe_of pd']; exact Sym2.mem_mk_right _ _
  obtain ⟨y1, e1⟩ := other _ pz mz (Or.inl rfl)
  obtain ⟨y2, e2⟩ := other d pdn md (Or.inr pd')
  have y12 : y1 ≠ y2 := by
    intro c0
    rw [c0, ← e2] at e1
    exact dne (I.S.F.pe_inj pdn pz e1.symm)
  -- the two edges are selected, and already after the announcement
  have both : ∀ j, j ∈ I.S.sl a → I.S.lv j = r → I.S.F.par j ≠ none →
      (j = .inl z ∨ (I.famF s r).par j = some (.inl z)) → ∀ y, I.S.F.pe j = Sym2.map Sum.inl s(z, y) →
      s(z, y) ∈ realG I.S ω ∧
        s(z, y) ∈ conE M I.S (cst (ru I.S.m) RS.init a (t.val + 1)) := by
    intro j sj lj pj kind y ey
    refine ⟨?_, ?_⟩
    · refine mem_realE.2 (mem_image.2 ⟨j, (I.S.mem_selv ω j).2 ⟨?_, pj⟩, ey⟩)
      rw [lj, ← I.sl_words h s r]; exact sj
    · have final : (cst (ru I.S.m) RS.init a (rlen I.S.es I.S.m)).s.pres j = some true := (mem_filter.1 sj).2
      have now := persist (I.fam s r) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r) pa (z := .inl z) (j := j)
        (t := rlen I.S.es I.S.m) tl an kind tl le_rfl final
      refine mem_filter.2 ⟨mem_univ _, ⟨j, now, ey⟩, z, Sym2.mem_mk_left _ _, zh, mem_union.2 ?_⟩
      exact ann_mem I.S.m a tl t0 an _ (Nat.lt_succ_self _)
  obtain ⟨r1, c1⟩ := both _ sz lzs pz (Or.inl rfl) y1 e1
  obtain ⟨r2, c2⟩ := both d sd ld pdn (Or.inr pd) y2 e2
  exact ⟨d, .inl z, d, y1, y2, y12, pd, sd, Or.inl rfl, Or.inr rfl, fun j hj => hj, e1, e2, r1, r2, c1, c2⟩

/-- The test graph of a configuration is made of its selected edges. -/
lemma cK_sub {ω} (h : (I.S.D G).Possible ω) (s : Bool) (r : Fin I.S.R) (t : Fin I.S.H)
    {ω'} (h' : (I.S.D G).Possible ω') (g : Letter (V n ⊕ V n))
    (other : ∀ ρ, ρ ≠ r → I.S.words ω' ρ = I.S.words ω ρ)
    (ag : ∀ u : Fin I.S.H, u.val < t.val → I.wd s (I.S.words ω' r) u = I.wd s (I.S.words ω r) u)
    (lt : I.wd s (I.S.words ω' r) t = g) :
    ru I.S.m t.val (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω r)) t.val) g =
        cst (ru I.S.m) RS.init (I.wd s (I.S.words ω' r)) (t.val + 1) ∧
      I.cK ω s r t.val g ⊆ M ∪ realG I.S ω' := by
  have F : ru I.S.m t.val (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω r)) t.val) g =
      cst (ru I.S.m) RS.init (I.wd s (I.S.words ω' r)) (t.val + 1) := by
    rw [show cst (ru I.S.m) RS.init (I.wd s (I.S.words ω' r)) (t.val + 1) =
        ru I.S.m t.val (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω' r)) t.val)
          (I.wd s (I.S.words ω' r) t) from cst_succ _ _ _ t, lt, cst_congr (ru I.S.m) RS.init ag]
  refine ⟨F, fun e he => ?_⟩
  unfold cK at he
  rw [F] at he
  simp only [mem_union] at he
  rcases he with (he | he) | he
  · exact mem_union_left _ he
  · exact mem_union_right _ (I.conE_sub h' s r _ t.isLt he)
  · obtain ⟨ρ, f, j, hj, lj, p, pj⟩ := I.mem_befE.1 he
    have ne : ρ ≠ r := by
      intro c
      subst c
      cases s
      exacts [lt_irrefl _ f, lt_irrefl _ f]
    refine mem_union_right _ (mem_realE.2 (mem_image.2 ⟨j, (I.S.mem_selv ω' j).2 ⟨?_, p⟩, pj⟩))
    rw [lj, other ρ ne]; exact hj

/-- `M` and a possible selection: loopless, degrees at most two. -/
lemma MG_ok {ω} (h : (I.S.D G).Possible ω) :
    IsLoopless (M ∪ realG I.S ω) ∧ ∀ v, deg (M ∪ realG I.S ω) v ≤ 2 := by
  obtain ⟨sub, degG, -⟩ := I.sel_ok h
  constructor
  · intro e he
    rcases mem_union.1 he with m | m
    · exact (Q n).not_isDiag_of_mem_edgeSet (I.hD.maximal.1.1 e m)
    · exact (Q n).not_isDiag_of_mem_edgeSet (mem_freeE.1 (supp_free I.hD (sub m))).1
  · intro v
    have h1 : deg (M ∪ realG I.S ω) v ≤ deg M v + deg (realG I.S ω) v := by
      unfold deg
      rw [filter_union]
      exact card_union_le _ _
    have h2 := degG v
    have h3 : deg M v ≤ 1 := I.hD.maximal.1.2 v
    unfold bdem at h2
    omega

lemma noM_hole {z : V n} (hz : z ∈ holes M) (y : V n) : s(z, y) ∉ M := by
  intro c
  have m0 : deg M z = 0 := (mem_filter.1 hz).2
  unfold deg at m0
  rw [card_eq_zero, filter_eq_empty_iff] at m0
  exact m0 c (Sym2.mem_mk_left _ _)

/-! ### The watching lemma for chords -/

/-- A successful test of a chord whose end `u` is not special. -/
structure CTest (u v : V n) (ω : Fin I.S.N → Letter (V n ⊕ V n)) (s : Bool) (r : Fin I.S.R)
    (t : Fin I.S.H) (g : Letter (V n ⊕ V n)) (b : V n) : Prop where
  early : I.S.Early t.val
  pos : 0 < I.kr s r (I.wd s (I.S.words ω r)) t.val g
  hit : I.Hit u v ω s r t.val g b

/-- **Two successful tests of the same chord announce the same hole.** -/
theorem chord_core {ω} (h : (I.S.D G).Possible ω) {u v : V n} (su : u ∉ specialEnds M k) {s : Bool}
    {r₀ r₁ : Fin I.S.R} {t₀ t₁ : Fin I.S.H} {g₀ g₁ : Letter (V n ⊕ V n)} {b₀ b₁ : V n}
    (T0 : I.CTest u v ω s r₀ t₀ g₀ b₀) (T1 : I.CTest u v ω s r₁ t₁ g₁ b₁)
    (later : (r₁ = r₀ ∧ t₀.val ≤ t₁.val) ∨ I.Farther s r₁ r₀) : b₁ = b₀ := by
  classical
  have hD := I.hD
  have tl : ∀ t : Fin I.S.H, t.val < rlen I.S.es I.S.m := fun t => t.isLt
  obtain ⟨b0h, l0, d0, pe0, rb0⟩ := T0.hit.path su
  obtain ⟨b1h, l1, d1, pe1, rb1⟩ := T1.hit.path su
  obtain ⟨ω0, p0, o0, af0, ef0⟩ := I.complete_one h s r₀ t₀ g₀ T0.pos
  obtain ⟨ω1, p1, o1, af1, ef1⟩ := I.complete_one h s r₁ t₁ g₁ T1.pos
  obtain ⟨F0, K0H⟩ := I.cK_sub h s r₀ t₀ p0 g₀ o0 af0 ef0
  obtain ⟨F1, K1H⟩ := I.cK_sub h s r₁ t₁ p1 g₁ o1 af1 ef1
  set K0 := I.cK ω s r₀ t₀.val g₀ with hK0
  set K1 := I.cK ω s r₁ t₁.val g₁ with hK1
  obtain ⟨-, H1d⟩ := I.MG_ok p1
  set H1 := M ∪ realG I.S ω1 with hH1
  have far10 : r₁ = r₀ ∨ I.Farther s r₁ r₀ := later.imp (fun e => e.1) id
  have em0 : annOf (I.wd s (I.S.words ω0 r₀) t₀) = some (.inl b₀) := by rw [ef0]; exact T0.hit.ann
  have em1 : annOf (I.wd s (I.S.words ω1 r₁) t₁) = some (.inl b₁) := by rw [ef1]; exact T1.hit.ann
  obtain ⟨-, b0lv⟩ := I.announced_level p0 s r₀ (tl t₀) em0
  obtain ⟨b1side, b1lv⟩ := I.announced_level p1 s r₁ (tl t₁) em1
  obtain ⟨-, j1, j2, y1, y2, y12, -, -, -, -, -, -, -, -, -, c1, c2⟩ := I.two_contacts p0 s r₀ t₀ em0 b0h
  -- the two contacts of `b₀` are in `K0`
  have inK0 : ∀ y, s(b₀, y) ∈ conE M I.S (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω0 r₀)) (t₀.val + 1)) →
      s(b₀, y) ∈ K0 := by
    intro y hy
    rw [hK0]
    unfold cK
    rw [F0]
    exact mem_union_left _ (mem_union_right _ hy)
  have k1 := inK0 y1 c1
  have k2 := inK0 y2 c2
  have nl : ∀ y, s(b₀, y) ∈ K0 → b₀ ≠ y := by
    intro y hy c
    exact l0 _ hy (Sym2.mk_isDiag_iff.2 c)
  -- the path of the first test
  obtain ⟨uv, du, dv, ruv⟩ := pe0
  obtain ⟨w⟩ := ruv
  set p := w.toPath.1 with hp
  have pp : p.IsPath := w.toPath.2
  have pedge : ∀ i, i < p.length → s(p.getVert i, p.getVert (i + 1)) ∈ K0 := fun i hi =>
    (edgeGraph_adj.1 (p.adj_getVert_succ hi)).1
  have inj : ∀ i j, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j := fun i j hi hj e =>
    pp.getVert_injOn hi hj e
  have gv0 : p.getVert 0 = u := p.getVert_zero
  have gvl : p.getVert p.length = v := p.getVert_length
  have len0 : 0 < p.length := by
    refine Nat.pos_of_ne_zero fun c => uv ?_
    calc u = p.getVert 0 := gv0.symm
      _ = p.getVert p.length := by rw [c]
      _ = v := gvl
  -- the neighbours in a path component
  have nbr : ∀ i, i ≤ p.length → ∀ y, s(p.getVert i, y) ∈ K0 →
      (0 < i ∧ y = p.getVert (i - 1)) ∨ (i < p.length ∧ y = p.getVert (i + 1)) := by
    intro i hi y hy
    rcases Nat.eq_zero_or_pos i with z | z
    · subst z
      have e := pedge 0 len0
      rw [gv0] at hy e
      exact Or.inr ⟨len0, one_nbr du.le e hy⟩
    rcases eq_or_lt_of_le hi with q | q
    · have e := pedge (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega, Sym2.eq_swap, q, gvl] at e
      rw [q, gvl] at hy
      exact Or.inl ⟨by omega, q ▸ one_nbr dv.le e hy⟩
    · have e1 := pedge (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega, Sym2.eq_swap] at e1
      have e2 := pedge i q
      have ne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun c => by
        have := inj _ _ (by omega) (by omega) c
        omega
      rcases two_nbrs (d0 _) ne e1 e2 hy with c | c
      exacts [Or.inl ⟨z, c⟩, Or.inr ⟨q, c⟩]
  have onp : ∀ z, Reach K0 u z → z ∈ p.support := by
    have step : ∀ a c, a ∈ p.support → (edgeGraph K0).Adj a c → c ∈ p.support := by
      intro a c ha hac
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 ha
      rcases nbr i hi c (edgeGraph_adj.1 hac).1 with ⟨-, e⟩ | ⟨-, e⟩
      all_goals rw [e]; exact p.getVert_mem_support _
    intro z hz
    obtain ⟨q⟩ := hz
    exact walk_stays step q p.start_mem_support z q.end_mem_support
  obtain ⟨jb, jbe, jbl⟩ := Walk.mem_support_iff_exists_getVert.1 (onp b₀ rb0)
  have deg_b0 : 2 ≤ deg K0 b₀ := by
    have sub : ({s(b₀, y1), s(b₀, y2)} : Finset (Sym2 (V n))) ⊆ K0.filter fun e => b₀ ∈ e := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      exacts [mem_filter.2 ⟨k1, Sym2.mem_mk_left _ _⟩, mem_filter.2 ⟨k2, Sym2.mem_mk_left _ _⟩]
    have := card_le_card sub
    rwa [card_pair fun e => y12 (Sym2.congr_right.1 e)] at this
  have jb0 : 0 < jb := Nat.pos_of_ne_zero fun c => by
    rw [c, gv0] at jbe
    rw [← jbe] at deg_b0
    omega
  have jbL : jb < p.length := lt_of_le_of_ne jbl fun c => by
    rw [c, gvl] at jbe
    rw [← jbe] at deg_b0
    omega
  -- `s₁`, `s₂` are covered, hence inner vertices
  set s1 := p.getVert (jb - 1) with hs1
  set s2 := p.getVert (jb + 1) with hs2
  have e1 : s(b₀, s1) ∈ K0 := by
    have := pedge (jb - 1) (by omega)
    rwa [show jb - 1 + 1 = jb by omega, Sym2.eq_swap, jbe] at this
  have e2 : s(b₀, s2) ∈ K0 := by
    have := pedge jb jbL
    rwa [jbe] at this
  have s12 : s1 ≠ s2 := fun c => by
    have := inj _ _ (by omega) (by omega) c
    omega
  have inner : ∀ y, s(b₀, y) ∈ K0 → 2 ≤ deg K0 y := by
    intro y hy
    have yR : s(b₀, y) ∈ realG I.S ω0 := (mem_union.1 (K0H hy)).resolve_left (noM_hole b0h y)
    have free := supp_free hD ((I.sel_ok p0).1 yR)
    have ycov : y ∉ holes M := fun c => holes_indep hD free b0h c
    obtain ⟨m, hm, ym⟩ := edge_of_deg_pos (H := M) (v := y) (Nat.pos_of_ne_zero fun c =>
      ycov (mem_filter.2 ⟨mem_univ _, c⟩))
    have mK : m ∈ K0 := by
      rw [hK0]; exact mem_union_left _ (mem_union_left _ hm)
    have ne : m ≠ s(b₀, y) := by
      intro c
      rw [c] at hm
      exact noM_hole b0h y hm
    have sub : ({m, s(b₀, y)} : Finset (Sym2 (V n))) ⊆ K0.filter fun e => y ∈ e := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      exacts [mem_filter.2 ⟨mK, ym⟩, mem_filter.2 ⟨hy, Sym2.mem_mk_right _ _⟩]
    have := card_le_card sub
    rwa [card_pair ne] at this
  have j1' : 1 < jb := by
    refine lt_of_le_of_ne jb0 fun c => ?_
    have s1u : s1 = u := by rw [hs1, ← c]; exact gv0
    have := inner s1 e1
    rw [s1u] at this
    omega
  have j2' : jb + 1 < p.length := by
    refine lt_of_le_of_ne (by omega) fun c => ?_
    have s2v : s2 = v := by rw [hs2, c]; exact gvl
    have := inner s2 e2
    rw [s2v] at this
    omega
  -- point (ii) in the second configuration
  have ag10 : ∀ q : Fin I.S.H, q.val < t₀.val → I.wd s (I.S.words ω1 r₀) q = I.wd s (I.S.words ω r₀) q := by
    intro q hq
    rcases later with ⟨e, le⟩ | far
    · rw [← e]; exact af1 q (lt_of_lt_of_le hq le)
    · have n1 : r₀ ≠ r₁ := by
        intro c
        rw [c] at far
        unfold Farther at far
        cases s
        exacts [lt_irrefl _ far, lt_irrefl _ far]
      rw [o1 r₀ n1]
  have only : ∀ y, s(b₀, y) ∈ H1 → y = s1 ∨ y = s2 := by
    intro y hy
    have yR : s(b₀, y) ∈ realG I.S ω1 := (mem_union.1 hy).resolve_left (noM_hole b0h y)
    -- the designated child, from the first configuration
    obtain ⟨d, a1, a2, z1, z2, z12, pd, sd, k1', k2', two, q1, q2, m1, m2, -, -⟩ :=
      I.two_contacts p0 s r₀ t₀ em0 b0h
    have mine : ∀ z, s(b₀, z) ∈ realG I.S ω0 → z = s1 ∨ z = s2 := by
      intro z hz
      obtain ⟨-, H0d⟩ := I.MG_ok p0
      exact two_nbrs (H0d b₀) s12 (K0H e1) (K0H e2) (mem_union_right _ hz)
    have t00 : 1 ≤ t₀.val := Nat.one_le_iff_ne_zero.2 T0.early.1
    have pt := point_two (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀)
      (a₁ := I.wd s (I.S.words ω0 r₀)) (a₂ := I.wd s (I.S.words ω1 r₀)) (I.pr_words p0 s r₀)
      (I.pr_words p1 s r₀) (tl t₀) t00 (fun q hq => (af0 q hq).trans (ag10 q hq).symm) em0 pd sd
    obtain ⟨j, hj, pn, pj⟩ := I.mem_outG_at (v := .inl b₀)
      (Sym2.mem_map.2 ⟨b₀, Sym2.mem_mk_left _ _, rfl⟩) (mem_realE.1 yR)
    rw [b0lv] at hj
    have sj : j ∈ I.S.sl (I.wd s (I.S.words ω1 r₀)) := by rw [I.sl_words p1 s r₀]; exact hj
    have jk : j = .inl b₀ ∨ j = d := by
      have : (.inl b₀ : V n ⊕ V n) ∈ I.S.F.pe j := by
        rw [pj]; exact Sym2.mem_map.2 ⟨b₀, Sym2.mem_mk_left _ _, rfl⟩
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 pn
      rw [I.S.F.pe_of hq] at this
      rcases Sym2.mem_iff.1 this with c | c
      · exact Or.inl c.symm
      · have l : I.S.lv j = r₀ := by rw [← b0lv, c]; exact I.S.hlv j q hq
        exact Or.inr (pt.1 j (by rw [famF_par, if_pos l, hq, c]) sj)
    rcases two j jk with c | c
    · rw [c, q1] at pj
      have := Sym2.congr_right.1 (Sym2.map.injective Sum.inl_injective pj)
      rw [← this]; exact mine z1 m1
    · rw [c, q2] at pj
      have := Sym2.congr_right.1 (Sym2.map.injective Sum.inl_injective pj)
      rw [← this]; exact mine z2 m2
  -- the edges of the path away from `b₀` are still there
  have keep : ∀ a c, s(a, c) ∈ K0 → a ≠ b₀ → c ≠ b₀ → s(a, c) ∈ K1 := by
    intro a c he ab cb
    have vb : b₀ ∉ s(a, c) := by
      intro c3
      rcases Sym2.mem_iff.1 c3 with c4 | c4
      exacts [ab c4.symm, cb c4.symm]
    have mK' := he
    rw [hK0] at mK'
    unfold cK at mK'
    simp only [mem_union] at mK'
    rcases mK' with (mK' | mK') | mK'
    · rw [hK1]; exact mem_union_left _ (mem_union_left _ mK')
    swap
    · rw [hK1]
      refine mem_union_right _ ?_
      rcases far10 with e3 | far
      · rw [e3]; exact mK'
      obtain ⟨ρ, f, rest⟩ := I.mem_befE.1 mK'
      refine I.mem_befE.2 ⟨ρ, ?_, rest⟩
      unfold Farther at far f ⊢
      cases s
      exacts [lt_trans f far, lt_trans far f]
    · -- a contact of a hole announced before `t₀`
      rw [F0] at mK'
      obtain ⟨-, ⟨j, pres, pj⟩, z, ze, zh, za⟩ := mem_filter.1 mK'
      have zb : z ≠ b₀ := fun c3 => vb (c3 ▸ ze)
      obtain ⟨q, hq, qt, an⟩ := ann_pos I.S.m _ _ _ (mem_union.1 za)
      have qtt : q < t₀.val := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 qt with c3 | c3
        · exact c3
        · exfalso
          have : (⟨q, hq⟩ : Fin (rlen I.S.es I.S.m)) = t₀ := Fin.ext c3
          have an' : annOf (I.wd s (I.S.words ω0 r₀) t₀) = some (.inl z) := this ▸ an
          exact zb (Sum.inl_injective (Option.some.inj (an'.symm.trans em0)))
      have q0 : q ≠ 0 := by
        intro c3
        have p3 := rk_pos_of_rp (I.fam s r₀) I.S.es I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.pr_words p0 s r₀) ⟨q, hq⟩
        unfold rk at p3
        rw [if_pos c3] at p3
        split at p3
        · rename_i c6 hl
          exact absurd (an.symm.trans (congrArg annOf hl)) (by simp [annOf])
        · exact lt_irrefl _ p3
      have kj : j = .inl z ∨ (I.famF s r₀).par j = some (.inl z) := by
        have sj : j ∈ fsel I.S.es I.S.m (I.wd s (I.S.words ω0 r₀)) :=
          mem_filter.2 ⟨mem_univ _, pres_mono (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀)
            (I.pr_words p0 s r₀) (t' := rlen I.S.es I.S.m) (tl t₀) le_rfl pres⟩
        obtain ⟨l, pn⟩ := I.sl_sub s r₀ (I.pr_words p0 s r₀) sj
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 pn
        have : (.inl z : V n ⊕ V n) ∈ I.S.F.pe j := by rw [pj]; exact Sym2.mem_map.2 ⟨z, ze, rfl⟩
        rw [I.S.F.pe_of hy] at this
        rcases Sym2.mem_iff.1 this with c3 | c3
        · exact Or.inl c3.symm
        · exact Or.inr (by rw [famF_par, if_pos l, hy, c3])
      have early0 := persist (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀) (I.pr_words p0 s r₀)
        (t := t₀.val + 1) hq an kj (by omega) (tl t₀) pres
      have ag : ∀ i : Fin (rlen I.S.es I.S.m), i.val < t₀.val →
          I.wd s (I.S.words ω0 r₀) i = I.wd s (I.S.words ω1 r₀) i :=
        fun i hi => (af0 i hi).trans (ag10 i hi).symm
      have an1 : annOf (I.wd s (I.S.words ω1 r₀) ⟨q, hq⟩) = some (.inl z) :=
        (congrArg annOf (ag ⟨q, hq⟩ qtt)).symm.trans an
      have pres1 : (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω1 r₀)) (q + 1)).s.pres j = some true := by
        rw [cst_congr (ru I.S.m) RS.init (w := I.wd s (I.S.words ω1 r₀)) (w' := I.wd s (I.S.words ω0 r₀))
          fun i hi => (ag i (by omega)).symm]
        exact early0
      rcases later with ⟨e3, le3⟩ | far
      · rw [hK1]
        unfold cK
        refine mem_union_left _ (mem_union_right _ ?_)
        rw [F1, e3]
        refine mem_filter.2 ⟨mem_univ _, ⟨j, ?_, pj⟩, z, ze, zh, mem_union.2 ?_⟩
        · exact pres_mono (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀) (I.pr_words p1 s r₀)
            (t' := t₁.val + 1) (by omega) (tl t₁) pres1
        · exact ann_mem I.S.m _ hq q0 an1 _ (by omega)
      · rw [hK1]
        refine mem_union_right _ ?_
        have final := pres_mono (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀) (I.pr_words p1 s r₀)
          (t' := rlen I.S.es I.S.m) (tl ⟨q, hq⟩) le_rfl pres1
        have sj : j ∈ I.S.sl (I.wd s (I.S.words ω1 r₀)) := mem_filter.2 ⟨mem_univ _, final⟩
        obtain ⟨l, pn⟩ := I.sl_sub s r₀ (I.pr_words p1 s r₀) sj
        have r10 : r₀ ≠ r₁ := by
          intro c
          rw [c] at far
          unfold Farther at far
          cases s
          exacts [lt_irrefl _ far, lt_irrefl _ far]
        refine I.mem_befE.2 ⟨r₀, far, j, ?_, l, pn, pj⟩
        rw [← o1 r₀ r10, ← I.sl_words p1 s r₀]; exact sj
  -- the edges of the path that are in `K1`
  have pk : ∀ i, i < p.length → i ≠ jb → i + 1 ≠ jb → s(p.getVert i, p.getVert (i + 1)) ∈ K1 := by
    intro i hi a c
    refine keep _ _ (pedge i hi) (fun e => ?_) (fun e => ?_)
    · rw [← jbe] at e; exact a (inj _ _ (by omega) jbl e)
    · rw [← jbe] at e; exact c (inj _ _ (by omega) jbl e)
  obtain ⟨-, du1, dv1, ruv1⟩ := pe1
  have sub1 : ∀ a c, s(a, c) ∈ K1 → s(a, c) ∈ H1 := fun a c m => K1H m
  -- the neighbours in `K1` of a vertex of the path other than `b₀`, given its two edges in `H1`
  have nbr1 : ∀ i, i ≤ p.length → i ≠ jb → (i + 1 = jb → s(p.getVert i, p.getVert (i + 1)) ∈ H1) →
      (i = jb + 1 → s(p.getVert i, p.getVert (i - 1)) ∈ H1) → ∀ y, s(p.getVert i, y) ∈ K1 →
      (0 < i ∧ y = p.getVert (i - 1)) ∨ (i < p.length ∧ y = p.getVert (i + 1)) := by
    intro i hi ne hr hl y hy
    rcases Nat.eq_zero_or_pos i with z | z
    · subst z
      have e := pk 0 len0 (by omega) (by omega)
      rw [gv0] at hy e
      exact Or.inr ⟨len0, one_nbr du1.le e hy⟩
    rcases eq_or_lt_of_le hi with q | q
    · have e := pk (i - 1) (by omega) (by omega) (by omega)
      rw [show i - 1 + 1 = i by omega, Sym2.eq_swap, q, gvl] at e
      rw [q, gvl] at hy
      exact Or.inl ⟨by omega, q ▸ one_nbr dv1.le e hy⟩
    · have left : s(p.getVert i, p.getVert (i - 1)) ∈ H1 := by
        by_cases c : i = jb + 1
        · exact hl c
        · have e := pk (i - 1) (by omega) (by omega) (by omega)
          rw [show i - 1 + 1 = i by omega, Sym2.eq_swap] at e
          exact sub1 _ _ e
      have right : s(p.getVert i, p.getVert (i + 1)) ∈ H1 := by
        by_cases c : i + 1 = jb
        · exact hr c
        · exact sub1 _ _ (pk i q ne c)
      have nq : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun c => by
        have := inj _ _ (by omega) (by omega) c
        omega
      rcases two_nbrs (H1d _) nq left right (sub1 _ _ hy) with c | c
      exacts [Or.inl ⟨z, c⟩, Or.inr ⟨q, c⟩]
  -- the two possible edges of `b₀`
  have closed : ∀ (S : V n → Prop), (∀ a c, S a → s(a, c) ∈ K1 → S c) → ∀ a c, S a → Reach K1 a c → S c := by
    intro S st a c ha r
    obtain ⟨q⟩ := r
    exact walk_stays (fun a' c' h1 h2 => st a' c' h1 (edgeGraph_adj.1 h2).1) q ha c q.end_mem_support
  have sides : s(b₀, s1) ∈ H1 ∧ s(b₀, s2) ∈ H1 := by
    have some : s(b₀, s1) ∈ H1 ∨ s(b₀, s2) ∈ H1 := by
      obtain ⟨-, a1, a2, z1, z2, -, -, -, -, -, -, -, -, -, -, -, -⟩ := I.two_contacts p0 s r₀ t₀ em0 b0h
      -- `b₀` or its child is selected in the second configuration
      obtain ⟨d, b1', b2', w1, w2, w12, pd, sd, k1', k2', two, q1, q2, -, -, -, -⟩ :=
        I.two_contacts p0 s r₀ t₀ em0 b0h
      have t00 : 1 ≤ t₀.val := Nat.one_le_iff_ne_zero.2 T0.early.1
      have pt := point_two (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀)
        (a₁ := I.wd s (I.S.words ω0 r₀)) (a₂ := I.wd s (I.S.words ω1 r₀)) (I.pr_words p0 s r₀)
        (I.pr_words p1 s r₀) (tl t₀) t00 (fun q hq => (af0 q hq).trans (ag10 q hq).symm) em0 pd sd
      obtain ⟨j, jk, sj⟩ : ∃ j, (j = .inl b₀ ∨ j = d) ∧ j ∈ I.S.sl (I.wd s (I.S.words ω1 r₀)) := by
        rcases pt.2 with c | c
        exacts [⟨_, Or.inl rfl, c⟩, ⟨_, Or.inr rfl, c⟩]
      obtain ⟨l, pn⟩ := I.sl_sub s r₀ (I.pr_words p1 s r₀) sj
      have inG : I.S.F.pe j ∈ I.S.outG ω1 := by
        refine mem_image_of_mem _ ((I.S.mem_selv ω1 j).2 ⟨?_, pn⟩)
        rw [l, ← I.sl_words p1 s r₀]; exact sj
      have fin : ∀ w, I.S.F.pe j = Sym2.map Sum.inl s(b₀, w) → s(b₀, s1) ∈ H1 ∨ s(b₀, s2) ∈ H1 := by
        intro w e
        have m : s(b₀, w) ∈ H1 := mem_union_right _ (mem_realE.2 (e ▸ inG))
        rcases only w m with c | c <;> rw [c] at m
        exacts [Or.inl m, Or.inr m]
      rcases two j jk with c | c
      · exact fin w1 (by rw [c]; exact q1)
      · exact fin w2 (by rw [c]; exact q2)
    have nb0 : ∀ y, s(b₀, y) ∈ H1 → ∀ y', s(b₀, y') ∈ H1 → (y ≠ s1 → y = s2) := fun y hy _ _ ne =>
      (only y hy).resolve_left ne
    constructor
    · by_contra c1'
      have m2' := some.resolve_left c1'
      -- the part of the path from `v` to `b₀` is closed
      have S := closed (fun z => ∃ i, jb ≤ i ∧ i ≤ p.length ∧ p.getVert i = z) ?_ v u
        ⟨p.length, by omega, le_rfl, gvl⟩ ruv1.symm
      · obtain ⟨i, a, b, e⟩ := S
        have := inj _ _ b (Nat.zero_le _) (e.trans gv0.symm)
        omega
      rintro a c ⟨i, ji, il, rfl⟩ m
      rcases eq_or_lt_of_le ji with q | q
      · rw [← q, jbe] at m
        have mH := sub1 _ _ m
        have : c = s2 := by
          rcases only c mH with c3 | c3
          · rw [c3] at mH; exact absurd mH c1'
          · exact c3
        exact ⟨jb + 1, by omega, by omega, this.symm⟩
      · rcases nbr1 i il (by omega) (fun c3 => by omega) (fun c3 => by
          have e : p.getVert (i - 1) = b₀ := by rw [show i - 1 = jb by omega]; exact jbe
          rw [e, Sym2.eq_swap, show p.getVert i = s2 by rw [c3]]
          exact m2') c m with ⟨-, e⟩ | ⟨e1', e⟩
        exacts [⟨i - 1, by omega, by omega, e.symm⟩, ⟨i + 1, by omega, by omega, e.symm⟩]
    · by_contra c2'
      have m1' := some.resolve_right c2'
      have S := closed (fun z => ∃ i, i ≤ jb ∧ p.getVert i = z) ?_ u v ⟨0, Nat.zero_le _, gv0⟩ ruv1
      · obtain ⟨i, a, e⟩ := S
        have := inj _ _ (by omega) le_rfl (e.trans gvl.symm)
        omega
      rintro a c ⟨i, ij, rfl⟩ m
      rcases eq_or_lt_of_le ij with q | q
      · rw [q, jbe] at m
        have mH := sub1 _ _ m
        have : c = s1 := by
          rcases only c mH with c3 | c3
          · exact c3
          · rw [c3] at mH; exact absurd mH c2'
        exact ⟨jb - 1, by omega, this.symm⟩
      · rcases nbr1 i (by omega) (by omega) (fun c3 => by
          have e : p.getVert (i + 1) = b₀ := by rw [c3]; exact jbe
          rw [e, Sym2.eq_swap, show p.getVert i = s1 by rw [hs1, show jb - 1 = i by omega]]
          exact m1') (fun c3 => by omega) c m with ⟨-, e⟩ | ⟨-, e⟩
        exacts [⟨i - 1, by omega, e.symm⟩, ⟨i + 1, by omega, e.symm⟩]
  -- hence the second component is the first path
  have inp : ∀ z, Reach K1 u z → ∃ i, i ≤ p.length ∧ p.getVert i = z := by
    intro z hz
    refine closed (fun z => ∃ i, i ≤ p.length ∧ p.getVert i = z) ?_ u z ⟨0, Nat.zero_le _, gv0⟩ hz
    rintro a c ⟨i, il, rfl⟩ m
    by_cases q : i = jb
    · rw [q, jbe] at m
      rcases only c (sub1 _ _ m) with c3 | c3
      exacts [⟨jb - 1, by omega, c3.symm⟩, ⟨jb + 1, by omega, c3.symm⟩]
    · rcases nbr1 i il q (fun c3 => by
        have e : p.getVert (i + 1) = b₀ := by rw [c3]; exact jbe
        rw [e, Sym2.eq_swap, show p.getVert i = s1 by rw [hs1, show jb - 1 = i by omega]]
        exact sides.1) (fun c3 => by
        have e : p.getVert (i - 1) = b₀ := by rw [show i - 1 = jb by omega]; exact jbe
        rw [e, Sym2.eq_swap, show p.getVert i = s2 by rw [c3]]
        exact sides.2) c m with ⟨-, e⟩ | ⟨e1', e⟩
      exacts [⟨i - 1, by omega, e.symm⟩, ⟨i + 1, by omega, e.symm⟩]
  -- `b₁` would have an edge in the first test
  by_contra bne
  obtain ⟨i, il, iz⟩ := inp b₁ rb1
  obtain ⟨y, hy⟩ : ∃ y, s(b₁, y) ∈ K0 := by
    rcases eq_or_lt_of_le il with q | q
    · have e := pedge (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega, Sym2.eq_swap, iz] at e
      exact ⟨_, e⟩
    · have e := pedge i q
      rw [iz] at e
      exact ⟨_, e⟩
  have mK' := hy
  rw [hK0] at mK'
  unfold cK at mK'
  simp only [mem_union] at mK'
  rcases mK' with (mK' | mK') | mK'
  · exact noM_hole b1h y mK'
  · rw [F0] at mK'
    have inR := I.conE_sub p0 s r₀ _ (tl t₀) mK'
    obtain ⟨-, -, z, ze, zh, za⟩ := mem_filter.1 mK'
    have zb : z = b₁ := by
      by_contra c3
      have es : s(b₁, y) = s(b₁, z) := (Sym2.mem_and_mem_iff (Ne.symm c3)).1 ⟨Sym2.mem_mk_left _ _, ze⟩
      have fe := supp_free hD ((I.sel_ok p0).1 inR)
      rw [es] at fe
      exact holes_indep hD fe b1h zh
    rw [zb] at za
    obtain ⟨q, hq, qt, an⟩ := ann_pos I.S.m _ _ _ (mem_union.1 za)
    have l := (I.announced_level p0 s r₀ hq an).2
    rw [b1lv] at l
    have le1 : t₀.val ≤ t₁.val := by
      rcases later with ⟨-, le⟩ | far
      · exact le
      · rw [l] at far
        unfold Farther at far
        cases s
        exacts [absurd far (lt_irrefl _), absurd far (lt_irrefl _)]
    have qtt : q < t₀.val := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 qt with c3 | c3
      · exact c3
      · exfalso
        have : (⟨q, hq⟩ : Fin (rlen I.S.es I.S.m)) = t₀ := Fin.ext c3
        have an' : annOf (I.wd s (I.S.words ω0 r₀) t₀) = some (.inl b₁) := this ▸ an
        exact bne (Sum.inl_injective (Option.some.inj (an'.symm.trans em0)))
    have an1 : annOf (I.wd s (I.S.words ω1 r₀) ⟨q, hq⟩) = some (.inl b₁) := by
      rw [ag10 ⟨q, hq⟩ qtt, ← af0 ⟨q, hq⟩ qtt]; exact an
    have em1' : annOf (I.wd s (I.S.words ω1 r₀) t₁) = some (.inl b₁) := by rw [← l]; exact em1
    exact once (I.fam s r₀) I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.famO s r₀) (I.pr_words p1 s r₀) hq (tl t₁)
      (lt_of_lt_of_le qtt le1) an1 em1'
  · obtain ⟨ρ, f, j, -, lj, pn, pj⟩ := I.mem_befE.1 mK'
    have : (.inl b₁ : V n ⊕ V n) ∈ I.S.F.pe j := by
      rw [pj]; exact Sym2.mem_map.2 ⟨b₁, Sym2.mem_mk_left _ _, rfl⟩
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 pn
    rw [I.S.F.pe_of hq] at this
    have l : I.S.lv (.inl b₁) = ρ := by
      rcases Sym2.mem_iff.1 this with c | c
      · rw [c]; exact lj
      · rw [c, ← I.S.hlv j q hq]; exact lj
    rw [b1lv] at l
    rw [← l] at f
    rcases far10 with e3 | far
    · rw [e3] at f
      unfold Farther at f
      cases s
      exacts [lt_irrefl _ f, lt_irrefl _ f]
    · unfold Farther at far f
      cases s
      exacts [lt_irrefl _ (lt_trans far f), lt_irrefl _ (lt_trans f far)]

/-! ### The dangers -/

/-- All the successful letters of one edge along a possible configuration announce the same vertex. -/
lemma chord_watch {ω} (h : (I.S.D G).Possible ω) (u v : V n) (s : Bool) [Nonempty (V n ⊕ V n)] :
    ∃ z : V n ⊕ V n, ∀ (r : Fin I.S.R) (t : Fin I.S.H) (g : Letter (V n ⊕ V n)),
      I.CT u v ω s r t g → annOf g = some z := by
  classical
  by_cases su : u ∈ specialEnds M k
  · by_cases ex : ∃ b, s(u, b) ∈ M
    · obtain ⟨b, hb⟩ := ex
      refine ⟨.inl b, fun r t g c => ?_⟩
      obtain ⟨-, -, -, b', hit⟩ := c
      rw [hit.ann, I.partner hb (hit.spec su)]
    · refine ⟨Classical.arbitrary _, fun r t g c => ?_⟩
      obtain ⟨-, -, -, b', hit⟩ := c
      exact absurd ⟨b', hit.spec su⟩ ex
  · set Succ : Finset (Fin I.S.R × Fin I.S.H) := univ.filter fun p => ∃ g b, I.CTest u v ω s p.1 p.2 g b
      with hS
    by_cases ne : Succ.Nonempty
    swap
    · refine ⟨Classical.arbitrary _, fun r t g c => absurd ⟨(r, t), ?_⟩ ne⟩
      obtain ⟨et, -, pos, b, hit⟩ := c
      exact mem_filter.2 ⟨mem_univ _, g, b, ⟨et, pos, hit⟩⟩
    -- the first successful position in the order of the reading
    obtain ⟨p, pS, least⟩ : ∃ p ∈ Succ, ∀ q ∈ Succ,
        (q.1 = p.1 ∧ p.2.val ≤ q.2.val) ∨ I.Farther s q.1 p.1 := by
      cases s
      · obtain ⟨p, pS, least⟩ := exists_min_image Succ (fun p => toLex (p.1, p.2)) ne
        refine ⟨p, pS, fun q hq => ?_⟩
        rcases Prod.Lex.le_iff.1 (least q hq) with c | ⟨c1, c2⟩
        exacts [Or.inr c, Or.inl ⟨c1.symm, c2⟩]
      · obtain ⟨p, pS, least⟩ := exists_min_image Succ (fun p => toLex (OrderDual.toDual p.1, p.2)) ne
        refine ⟨p, pS, fun q hq => ?_⟩
        rcases Prod.Lex.le_iff.1 (least q hq) with c | ⟨c1, c2⟩
        exacts [Or.inr c, Or.inl ⟨(OrderDual.toDual.injective c1).symm, c2⟩]
    obtain ⟨g0, b0, T0⟩ := (mem_filter.1 pS).2
    refine ⟨.inl b0, fun r t g c => ?_⟩
    obtain ⟨et, -, pos, b, hit⟩ := c
    have T1 : I.CTest u v ω s r t g b := ⟨et, pos, hit⟩
    have := I.chord_core h su T0 T1 (least (r, t) (mem_filter.2 ⟨mem_univ _, g, b, T1⟩))
    rw [hit.ann, this]

open Classical in
/-- **The dangers of one edge**: along every possible configuration, the local probabilities of the successful
letters add up to at most `m Δ 3 qb`. -/
theorem chordTest_danger (qb0 : 0 ≤ I.S.qb) {ω} (h : (I.S.D G).Possible ω) (u v : V n) (s : Bool) :
    ∑ i, ∑ g, (if I.ChordTest u v s i (Function.update ω i g) then
        cond s ((I.S.D G).pR i (Function.update ω i g)) ((I.S.D G).pL i (Function.update ω i g)) else 0) ≤
      I.S.m * I.S.Δ * (3 * I.S.qb) := by
  have Vne : Nonempty (V n ⊕ V n) := ⟨.inl fun _ => false⟩
  obtain ⟨z, hz⟩ := I.chord_watch h u v s
  set side : Fin I.S.H → Fin I.S.H ⊕ Fin I.S.H := fun t => cond s (Sum.inr t) (Sum.inl t) with hside
  have inj : Function.Injective side := by
    intro a b e
    simp only [hside] at e
    cases s
    exacts [Sum.inl.inj e, Sum.inr.inj e]
  have at_pos : ∀ r t g, I.ChordTest u v s (I.ps s r t) (Function.update ω (I.ps s r t) g) ↔
      I.CT u v ω s r t g := by
    intro r t g
    rw [I.chordTest_at, Function.update_self]
    refine I.CT_dep u v s r t g fun p hp => Function.update_of_ne (fun c => ?_) _ _
    rw [c] at hp
    cases s
    exacts [lt_irrefl _ hp, lt_irrefl _ hp]
  refine le_of_eq_of_le (I.S.sum_positions _ side (fun p hp => ?_) inj) ?_
  · refine sum_eq_zero fun g _ => ?_
    rw [if_neg]
    rintro ⟨r, t, e, -⟩
    exact hp r t e
  have p0 : ∀ i ω', 0 ≤ cond s ((I.S.D G).pR i ω') ((I.S.D G).pL i ω') := by
    intro i ω'
    cases s
    exacts [div_nonneg (marg_nonneg _ I.S.Pi_nonneg _) (marg_nonneg _ I.S.Pi_nonneg _),
      div_nonneg (marg_nonneg _ I.S.Pi_nonneg _) (marg_nonneg _ I.S.Pi_nonneg _)]
  have ple : ∀ r t g, cond s ((I.S.D G).pR (I.ps s r t) (Function.update ω (I.ps s r t) g))
        ((I.S.D G).pL (I.ps s r t) (Function.update ω (I.ps s r t) g)) ≤
      rk (I.fam s r) I.S.es I.S.m I.S.Δ t.val (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω r)) t.val) g := by
    intro r t g
    cases s
    exacts [I.S.pL_le G r t ω g, I.S.pR_le G r t ω g]
  have term : ∀ r t, ∑ g, (if I.ChordTest u v s (I.ps s r t) (Function.update ω (I.ps s r t) g) then
        cond s ((I.S.D G).pR (I.ps s r t) (Function.update ω (I.ps s r t) g))
          ((I.S.D G).pL (I.ps s r t) (Function.update ω (I.ps s r t) g)) else 0) ≤
      early (I.fam s r) I.S.es I.S.m I.S.Δ z t.val
        (cst (ru I.S.m) RS.init (I.wd s (I.S.words ω r)) t.val) := by
    intro r t
    by_cases et : I.S.Early t.val
    · exact I.S.term_le (I.fam s r) z et _
        (fun g => cond s ((I.S.D G).pR (I.ps s r t) (Function.update ω (I.ps s r t) g))
          ((I.S.D G).pL (I.ps s r t) (Function.update ω (I.ps s r t) g)))
        (fun g => I.ChordTest u v s (I.ps s r t) (Function.update ω (I.ps s r t) g)) (fun g => ple r t g)
        (fun g => p0 _ _) (fun g c _ => hz r t g ((at_pos r t g).1 c))
    · refine le_of_eq_of_le (sum_eq_zero fun g _ => ?_) ?_
      · rw [if_neg]
        intro c
        exact et ((at_pos r t g).1 c).1
      · unfold early
        rw [if_neg (show ¬ (t.val ≠ 0 ∧ (t.val - 1) % (I.S.m + 1) < I.S.m) from et)]
  have off : ∀ r, r ≠ I.S.lv z → (I.famF s r).q z = 0 := by
    intro r hr
    cases s <;> exact if_neg fun c => hr c.symm
  refine le_trans (sum_le_sum fun r _ => sum_le_sum fun t _ => ?_)
    (I.S.danger_all (I.fam s) z off (fun r => I.wd s (I.S.words ω r)) (fun r => I.pr_words h s r) qb0)
  exact term r t

/-! ### Coverage -/

/-- Two ends of an edge of `M` cannot both be late-free doubles of a possible configuration of positive law. -/
lemma no_special_pair (good : (I.S.D (Gm M I.S)).Good) {ω} (hlaw : 0 < (I.S.D (Gm M I.S)).law ω)
    {a0 b0 : V n} (ab : s(a0, b0) ∈ M) (ev : IsEvenV a0) (od : ¬ IsEvenV b0) (kk : k a0 < k b0)
    (ra : 0 < deg (realG I.S ω) a0) (rb : 0 < deg (realG I.S ω) b0) (la : a0 ∉ realT I.S ω)
    (lb : b0 ∉ realT I.S ω) : False := by
  have poss := IData.possible_of_law good hlaw
  have forb := IData.law_forbidden good hlaw
  obtain ⟨sub, -, -⟩ := I.sel_ok poss
  have hD := I.hD
  have spa : a0 ∈ specialEnds M k := mem_filter.2 ⟨mem_univ _, a0, b0, ab, ev, od, kk, Or.inl rfl⟩
  have spb : b0 ∈ specialEnds M k := mem_filter.2 ⟨mem_univ _, a0, b0, ab, ev, od, kk, Or.inr rfl⟩
  have early : ∀ z ∈ specialEnds M k, 0 < deg (realG I.S ω) z → z ∉ realT I.S ω →
      ∃ u' : Fin I.S.H, I.S.Early u'.val ∧ annOf (I.word ω (I.S.lv (.inl z)) z u') = some (.inl z) := by
    intro z sz pos nl
    obtain ⟨e, he, ze⟩ := edge_of_deg_pos pos
    have wz : 0 < wdeg x z := by
      have xe : 0 < x e := lt_of_le_of_ne (hD.x_weight.nonneg e) (Ne.symm (mem_wsupp.1 (sub he)))
      rw [wdeg_inc z]
      exact lt_of_lt_of_le xe (single_le_sum (fun i _ => hD.x_weight.nonneg i) (mem_inc.2 ⟨sub he, ze⟩))
    have sz' : 0 < specS M k x z := by unfold specS; rw [if_pos sz]; exact wz
    have q : 0 < I.S.F.q (.inl z) := by rw [I.q_inl, if_pos sz']; exact sz'
    have ne : Sym2.map Sum.inl e ≠ s((.inl z : V n ⊕ V n), .inr z) := by
      intro c
      have : (.inr z : V n ⊕ V n) ∈ Sym2.map Sum.inl e := by rw [c]; exact Sym2.mem_mk_right _ _
      obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 this
      exact Sum.inl_ne_inr hy
    obtain ⟨u', e', an, -⟩ := I.early_announce poss z q nl ne (mem_realE.1 he)
      (Sym2.mem_map.2 ⟨z, ze, rfl⟩) (I.leaf_taken poss sz') (Sym2.mem_mk_left _ _)
    exact ⟨u', e', an⟩
  obtain ⟨ua, ea, aa⟩ := early a0 spa ra la
  obtain ⟨ub, eb, ab'⟩ := early b0 spb rb lb
  rw [show I.word ω (I.S.lv (.inl a0)) a0 = (I.S.words ω (I.S.lv (.inl a0))).2 from if_pos ev] at aa
  rw [show I.word ω (I.S.lv (.inl b0)) b0 = (I.S.words ω (I.S.lv (.inl b0))).1 from if_neg od] at ab'
  refine forb (I.S.pos (I.S.lv (.inl a0), Sum.inr ua)) (I.S.pos (I.S.lv (.inl b0), Sum.inl ub)) ?_
  refine (mem_Gm M I.S).2 ⟨_, ua, _, ub, rfl, rfl, ea, eb, (I.lvlt _ _).2 kk,
    rk_pos_of_rp (I.S.Ke _) I.S.es I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.S.possible_words _ poss _).2.1 ua,
    rk_pos_of_rp (I.S.Ko _) I.S.es I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.S.possible_words _ poss _).1 ub,
    _, _, aa, ab', Or.inl ⟨a0, b0, rfl, rfl, ab⟩⟩

/-- **Coverage.** Every chord of `B` without late double is caught by a successful test. -/
theorem chordTest_cover (good : (I.S.D (Gm M I.S)).Good) {ω} (hlaw : 0 < (I.S.D (Gm M I.S)).law ω)
    {u v : V n} {s : Bool} (or : Oriented M k u v s) (inB : s(u, v) ∈ BB)
    (ch : s(u, v) ∈ chords M (realG I.S ω) (realT I.S ω)) : ∃ i, I.ChordTest u v s i ω := by
  classical
  have hD := I.hD
  have poss := IData.possible_of_law good hlaw
  obtain ⟨sub, -, -⟩ := I.sel_ok poss
  obtain ⟨HL, Hd⟩ := I.MG_ok poss
  set R := realG I.S ω with hR
  set T := realT I.S ω with hT
  set H := M ∪ R with hH
  have free : ∀ e ∈ R, e ∈ freeE M := fun e he => supp_free hD (sub he)
  -- the component, seen from `u`
  obtain ⟨pe, ⟨g1, g1R, g1c⟩, nolate⟩ : PathEnds H u v ∧ (∃ g ∈ R, InComp H u g) ∧
      ∀ t ∈ T, ¬ Reach H u t := by
    obtain ⟨-, a, b, e, p, ⟨g, gR, gc⟩, nl⟩ := mem_filter.1 ch
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p, ⟨g, gR, gc⟩, nl⟩
    · obtain ⟨p1, p2, p3, p4⟩ := p
      refine ⟨⟨p1.symm, p3, p2, p4.symm⟩, ⟨g, gR, ?_⟩, fun t tt r => nl t tt (p4.trans r)⟩
      obtain ⟨z, zg, rz⟩ := gc
      exact ⟨z, zg, p4.symm.trans rz⟩
  obtain ⟨uv, du, dv, ruv⟩ := pe
  have pe' : PathEnds H u v := ⟨uv, du, dv, ruv⟩
  have vadj : ∀ a b : V n, s(a, b) ∈ H → a ≠ b → Reach H a b := fun a b m ne =>
    (edgeGraph_adj.2 ⟨m, ne⟩ : (edgeGraph H).Adj a b).reachable
  have Mne : ∀ a b : V n, s(a, b) ∈ M → a ≠ b := fun a b m c =>
    HL _ (mem_union_left _ m) (Sym2.mk_isDiag_iff.2 c)
  have parity : ∀ a b : V n, s(a, b) ∈ M → (IsEvenV a ↔ ¬ IsEvenV b) := by
    intro a b m
    have sg := Combined.sgn_adj (hD.maximal.1.1 _ m)
    unfold sgn at sg
    by_cases p : IsEvenV a <;> by_cases q : IsEvenV b
    · rw [if_pos p, if_pos q] at sg; norm_num at sg
    · exact ⟨fun _ => q, fun _ => p⟩
    · exact ⟨fun c => absurd c p, fun c => absurd q c⟩
    · rw [if_neg p, if_neg q] at sg; norm_num at sg
  have degMR : ∀ z, deg H z ≤ deg M z + deg R z := fun z => by
    unfold deg
    rw [hH, filter_union]
    exact card_union_le _ _
  by_cases su : u ∈ specialEnds M k
  · -- `u` special: the announcement at its partner
    obtain ⟨-, a0, b0, ab, ev, od, kk, e0⟩ := mem_filter.1 su
    obtain ⟨w, uw, kind⟩ : ∃ w, s(u, w) ∈ M ∧ ((u = a0 ∧ w = b0) ∨ (u = b0 ∧ w = a0)) := by
      rcases e0 with e0 | e0
      · exact ⟨b0, e0 ▸ ab, Or.inl ⟨e0, rfl⟩⟩
      · exact ⟨a0, by rw [e0, Sym2.eq_swap]; exact ab, Or.inr ⟨e0, rfl⟩⟩
    have uwn := Mne u w uw
    have uwR : Reach H u w := vadj u w (mem_union_left _ uw) uwn
    have sw : w ∈ specialEnds M k := by
      refine mem_filter.2 ⟨mem_univ _, a0, b0, ab, ev, od, kk, ?_⟩
      rcases kind with ⟨-, c⟩ | ⟨-, c⟩
      exacts [Or.inr c, Or.inl c]
    have wR : 0 < deg R w := by
      refine Nat.pos_of_ne_zero fun c => ?_
      have dw : deg H w ≤ 1 := by
        have h1 := degMR w
        have h2 : deg M w ≤ 1 := hD.maximal.1.2 w
        omega
      have wu : s(w, u) ∈ H := by rw [Sym2.eq_swap]; exact mem_union_left _ uw
      have S : v = u ∨ v = w := by
        obtain ⟨q⟩ := ruv
        refine walk_stays (S := fun z => z = u ∨ z = w) (fun a b ha hab => ?_) q (Or.inl rfl) v
          q.end_mem_support
        have m := (edgeGraph_adj.1 hab).1
        rcases ha with rfl | rfl
        · exact Or.inr (one_nbr du.le (mem_union_left _ uw) m)
        · exact Or.inl (one_nbr dw wu m)
      rcases S with c' | c'
      · exact uv c'.symm
      · have := (mem_freeE.1 or.free).2
        rw [c'] at this
        exact this uw
    have nlw : w ∉ T := fun c => nolate w c uwR
    have wsd : 0 < wdeg x w := by
      obtain ⟨e, he, we⟩ := edge_of_deg_pos wR
      have xe : 0 < x e := lt_of_le_of_ne (hD.x_weight.nonneg e) (Ne.symm (mem_wsupp.1 (sub he)))
      rw [wdeg_inc w]
      exact lt_of_lt_of_le xe (single_le_sum (fun i _ => hD.x_weight.nonneg i) (mem_inc.2 ⟨sub he, we⟩))
    have sz' : 0 < specS M k x w := by unfold specS; rw [if_pos sw]; exact wsd
    have q : 0 < I.S.F.q (.inl w) := by rw [I.q_inl, if_pos sz']; exact sz'
    obtain ⟨e, he, we⟩ := edge_of_deg_pos wR
    have ne : Sym2.map Sum.inl e ≠ s((.inl w : V n ⊕ V n), .inr w) := by
      intro c
      have : (.inr w : V n ⊕ V n) ∈ Sym2.map Sum.inl e := by rw [c]; exact Sym2.mem_mk_right _ _
      obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 this
      exact Sum.inl_ne_inr hy
    obtain ⟨t, et, an, -⟩ := I.early_announce poss w q nlw ne (mem_realE.1 he)
      (Sym2.mem_map.2 ⟨w, we, rfl⟩) (I.leaf_taken poss sz') (Sym2.mem_mk_left _ _)
    set r := I.S.lv (.inl w) with hr
    have wpar : IsEvenV w ↔ s = true := by
      have h1 := parity u w uw
      have h2 := or.hu
      cases s <;> simp at h2 ⊢
      · by_contra c
        exact (h1.1 h2) c
      · by_contra c
        exact h2 (h1.2 c)
    have wword : I.word ω r w = I.wd s (I.S.words ω r) := by
      unfold Inst.word
      cases s <;> simp at wpar
      · rw [if_neg wpar]; rfl
      · rw [if_pos wpar]; rfl
    rw [wword] at an
    have far : I.Farther s r (I.S.lv (.inl v)) := by
      have vp := or.hv
      have up := or.hu
      cases s
      · change I.S.lv (.inl v) < r
        rw [hr, I.lvlt]
        have uev : IsEvenV u := up.2 rfl
        have vod : ¬ IsEvenV v := fun c => Bool.false_ne_true (vp.1 c)
        have kvu : k v ≤ k u := hD.order u v or.free uev vod
        rcases kind with ⟨c1, c2⟩ | ⟨c1, -⟩
        · rw [c2]
          exact lt_of_le_of_lt kvu (c1 ▸ kk : k u < k b0)
        · rw [c1] at uev; exact absurd uev od
      · change r < I.S.lv (.inl v)
        rw [hr, I.lvlt]
        have vev : IsEvenV v := vp.2 rfl
        have uod : ¬ IsEvenV u := fun c => Bool.noConfusion (up.1 c)
        have kuv : k u ≤ k v := hD.order v u (by rw [Sym2.eq_swap]; exact or.free) vev uod
        rcases kind with ⟨c1, -⟩ | ⟨c1, c2⟩
        · rw [c1] at uod; exact absurd ev uod
        · rw [c2]
          rw [← c1] at kk
          exact lt_of_lt_of_le kk kuv
    have pos := rk_pos_of_rp (I.fam s r) I.S.es I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 (I.pr_words poss s r) t
    refine ⟨I.ps s r t, (I.chordTest_at u v s r t ω).2 ?_⟩
    have letter : ω (I.ps s r t) = I.wd s (I.S.words ω r) t := by cases s <;> rfl
    rw [letter]
    exact ⟨et, far, pos, w, ⟨an, fun _ => uw, fun c => absurd su c⟩⟩
  · -- `u` not special: (D4)
    have sv : v ∉ specialEnds M k := by
      rcases or.kind with c | ⟨-, c, -⟩
      exacts [absurd c su, c]
    have vc : v ∉ holes M := by
      rcases or.kind with c | ⟨-, -, c⟩
      exacts [absurd c su, c]
    have no_special : ∀ z ∈ specialEnds M k, ¬ Reach H u z := by
      intro z sz rz
      obtain ⟨-, a0, b0, ab, ev, od, kk, e0⟩ := mem_filter.1 sz
      have abn := Mne a0 b0 ab
      have abR : Reach H a0 b0 := vadj a0 b0 (mem_union_left _ ab) abn
      have both : Reach H u a0 ∧ Reach H u b0 := by
        rcases e0 with e0 | e0
        · rw [e0] at rz; exact ⟨rz, rz.trans abR⟩
        · rw [e0] at rz; exact ⟨rz.trans abR.symm, rz⟩
      have spa : a0 ∈ specialEnds M k := mem_filter.2 ⟨mem_univ _, a0, b0, ab, ev, od, kk, Or.inl rfl⟩
      have spb : b0 ∈ specialEnds M k := mem_filter.2 ⟨mem_univ _, a0, b0, ab, ev, od, kk, Or.inr rfl⟩
      have hasR : ∀ z ∈ specialEnds M k, Reach H u z → 0 < deg R z := by
        intro z sz rz
        have zu : z ≠ u := fun c => su (c ▸ sz)
        have zv : z ≠ v := fun c => sv (c ▸ sz)
        have d2 := deg_two_of_inner HL Hd pe' rz zu zv
        have h1 := degMR z
        have h2 : deg M z ≤ 1 := hD.maximal.1.2 z
        omega
      exact I.no_special_pair good hlaw ab ev od kk (hasR a0 spa both.1) (hasR b0 spb both.2)
        (fun c => nolate a0 c both.1) (fun c => nolate b0 c both.2)
    have clean : CleanComp M R k u := ⟨no_special, g1, g1R, g1c⟩
    have cleanv : CleanComp M R k v := by
      refine ⟨fun z sz r => no_special z sz (ruv.trans r), g1, g1R, ?_⟩
      obtain ⟨z, zg, rz⟩ := g1c
      exact ⟨z, zg, ruv.symm.trans rz⟩
    have chord0 : s(u, v) ∈ chords M R ∅ := by
      refine mem_filter.2 ⟨or.free, u, v, rfl, pe', ⟨g1, g1R, g1c⟩, fun t ht => absurd ht (notMem_empty _)⟩
    have ext := hD.extremes R sub (I.sel_ok poss).2.1
    set lv : V n → Fin I.S.R := fun z => I.S.lv (.inl z) with hlv
    have same : ∀ e ∈ R, ∀ a ∈ e, ∀ b ∈ e, lv a = lv b ∧ k a = k b := by
      intro e he a ae b be
      by_cases c : a = b
      · rw [c]; exact ⟨rfl, rfl⟩
      have es : e = s(a, b) := (Sym2.mem_and_mem_iff c).1 ⟨ae, be⟩
      have m := sub he
      rw [es] at m
      exact ⟨I.lv_edge m, hD.x_rank a b m⟩
    have compE : ∀ e ∈ H, ∀ a ∈ e, Reach H u a → ∀ b ∈ e, Reach H u b := by
      intro e he a ae ra b be
      by_cases c : b = a
      · rw [c]; exact ra
      have es : e = s(a, b) := (Sym2.mem_and_mem_iff (Ne.symm c)).1 ⟨ae, be⟩
      exact ra.trans (vadj a b (es ▸ he) (Ne.symm c))
    have klv : ∀ a b : V n, k a ≤ k b → lv a ≤ lv b := fun a b h' =>
      not_lt.1 fun c => not_lt.2 h' ((I.lvlt b a).1 c)
    -- the edges of `R` of extreme rank in the component
    have extreme : ∀ e ∈ R, InComp H u e → (∀ e' ∈ R, InComp H u e' → ∀ a ∈ e, ∀ b ∈ e',
          cond s (k a ≤ k b) (k b ≤ k a)) →
        (∀ a ∈ e, I.Farther s (lv a) (lv v)) ∧ ∃ z ∈ e, (IsEvenV z ↔ s = true) ∧ DoubleHole M R z := by
      intro e he ec best
      have vp := or.hv
      have up := or.hu
      cases s
      · have uev : IsEvenV u := up.2 rfl
        have vod : ¬ IsEvenV v := fun c => Bool.false_ne_true (vp.1 c)
        obtain ⟨far, z, ze, zo, dh⟩ := ext.chord_top u v chord0 inB uev vod clean vc e
          ⟨he, ec, fun e' he' ic a ae b be => best e' he' ic a ae b be⟩
        exact ⟨fun a ae => (I.lvlt v a).2 (far a ae), z, ze,
          ⟨fun c => absurd c zo, fun c => Bool.noConfusion c⟩, dh⟩
      · have vev : IsEvenV v := vp.2 rfl
        have uod : ¬ IsEvenV u := fun c => Bool.noConfusion (up.1 c)
        have conv : ∀ e' : Sym2 (V n), InComp H u e' ↔ InComp H v e' := by
          intro e'
          exact ⟨fun ⟨z, zg, r⟩ => ⟨z, zg, ruv.symm.trans r⟩, fun ⟨z, zg, r⟩ => ⟨z, zg, ruv.trans r⟩⟩
        obtain ⟨far, z, ze, zo, dh⟩ := ext.chord_bottom v u (by rw [Sym2.eq_swap]; exact chord0)
          (by rw [Sym2.eq_swap]; exact inB) vev uod cleanv vc e
          ⟨he, (conv e).1 ec, fun e' he' ic a ae b be => best e' he' ((conv e').2 ic) a ae b be⟩
        exact ⟨fun a ae => (I.lvlt a v).2 (far a ae), z, ze, ⟨fun _ => rfl, fun _ => zo⟩, dh⟩
    -- the extreme level
    obtain ⟨emax, eR, ecomp, best⟩ : ∃ e ∈ R, InComp H u e ∧ ∀ e' ∈ R, InComp H u e' → ∀ a ∈ e, ∀ b ∈ e',
        cond s (k a ≤ k b) (k b ≤ k a) := by
      set C : Finset (V n) := univ.filter fun z => Reach H u z ∧ 0 < deg R z with hC
      have Cne : C.Nonempty := by
        obtain ⟨z, zg, rz⟩ := g1c
        exact ⟨z, mem_filter.2 ⟨mem_univ _, rz, card_pos.2 ⟨g1, mem_filter.2 ⟨g1R, zg⟩⟩⟩⟩
      have inC : ∀ e' ∈ R, InComp H u e' → ∀ b ∈ e', b ∈ C := by
        rintro e' he' ⟨z, ze, rz⟩ b be
        exact mem_filter.2 ⟨mem_univ _, compE e' (mem_union_right _ he') z ze rz b be,
          card_pos.2 ⟨e', mem_filter.2 ⟨he', be⟩⟩⟩
      obtain ⟨z, zC, zbest⟩ : ∃ z ∈ C, ∀ b ∈ C, cond s (k z ≤ k b) (k b ≤ k z) := by
        cases s
        · exact exists_max_image C k Cne
        · exact exists_min_image C k Cne
      obtain ⟨-, rz, dz⟩ := mem_filter.1 zC
      obtain ⟨e, he, ze⟩ := edge_of_deg_pos dz
      refine ⟨e, he, ⟨z, ze, rz⟩, fun e' he' ic a ae b be => ?_⟩
      rw [(same e he a ae z ze).2]
      exact zbest b (inC e' he' ic b be)
    set rmax := lv (emax.out.1) with hrm
    have out1 : emax.out.1 ∈ emax := emax.out_fst_mem
    obtain ⟨farR, hmax, hme, hpar, hdh⟩ := extreme emax eR ecomp best
    have rfar : I.Farther s rmax (lv v) := farR _ out1
    -- the double holes of the extreme level on the component, and their announcements
    set A : Finset (V n) := univ.filter fun z => Reach H u z ∧ (IsEvenV z ↔ s = true) ∧ DoubleHole M R z ∧
      lv z = rmax with hA
    have An : A.Nonempty := by
      refine ⟨hmax, mem_filter.2 ⟨mem_univ _, ?_, hpar, hdh, (same emax eR hmax hme _ out1).1⟩⟩
      obtain ⟨z, ze, rz⟩ := ecomp
      exact compE emax (mem_union_right _ eR) z ze rz hmax hme
    have each : ∀ z ∈ A, ∃ t : Fin I.S.H, I.S.Early t.val ∧
        annOf (I.wd s (I.S.words ω rmax) t) = some (.inl z) := by
      intro z hz
      obtain ⟨-, rz, zp, ⟨hole, d2⟩, lz⟩ := mem_filter.1 hz
      obtain ⟨f1, f2, ne, eq⟩ := card_eq_two.1 d2
      have m1 : f1 ∈ R.filter (fun e => z ∈ e) := by rw [eq]; exact mem_insert_self _ _
      have m2 : f2 ∈ R.filter (fun e => z ∈ e) := by
        rw [eq]; exact mem_insert_of_mem (mem_singleton_self _)
      rw [mem_filter] at m1 m2
      have nsp : ¬ 0 < specS M k x z := by
        intro c
        unfold specS at c
        split_ifs at c with sz
        · exact no_special z sz rz
        · exact lt_irrefl _ c
      have q : 0 < I.S.F.q (.inl z) := by
        rw [I.q_inl, if_neg nsp, I.Fq]
        have : 1 < wdeg x z := I.two_regular poss ne m1.1 m1.2 m2.1 m2.2
        rw [if_pos this]
        linarith
      obtain ⟨t, et, an, -⟩ := I.early_announce poss z q (fun c => nolate z c rz)
        (fun c => ne (Sym2.map.injective Sum.inl_injective c)) (mem_realE.1 m1.1)
        (Sym2.mem_map.2 ⟨z, m1.2, rfl⟩) (mem_realE.1 m2.1) (Sym2.mem_map.2 ⟨z, m2.2, rfl⟩)
      have zword : I.word ω (lv z) z = I.wd s (I.S.words ω (lv z)) := by
        unfold Inst.word
        cases s <;> simp at zp
        · rw [if_neg zp]; rfl
        · rw [if_pos zp]; rfl
      change annOf (I.word ω (lv z) z t) = _ at an
      rw [zword, lz] at an
      exact ⟨t, et, an⟩
    have H0 := I.S.H_pos
    choose f fE fa using each
    set val : V n → ℕ := fun z => if h : z ∈ A then (f z h).val else 0 with hval
    obtain ⟨z, zA, mx⟩ := exists_max_image A val An
    obtain ⟨-, rz, zp, ⟨zh, -⟩, lz⟩ := mem_filter.1 zA
    set t := f z zA with ht
    set w := I.wd s (I.S.words ω rmax) with hw
    have pw : 0 < I.pr s rmax w := by rw [hw]; exact I.pr_words poss s rmax
    have state : ru I.S.m t.val (cst (ru I.S.m) RS.init w t.val) (w t) = cst (ru I.S.m) RS.init w (t.val + 1) :=
      (cst_succ (ru I.S.m) RS.init w t).symm
    set K := I.cK ω s rmax t.val (w t) with hK
    have KH : K ⊆ H := by
      intro e he
      rw [hK] at he
      unfold cK at he
      rw [← hw, state] at he
      simp only [mem_union] at he
      rcases he with (he | he) | he
      · exact mem_union_left _ he
      · exact mem_union_right _ (I.conE_sub poss s rmax _ t.isLt he)
      · obtain ⟨ρ, -, j, hj, lj, p, pj⟩ := I.mem_befE.1 he
        refine mem_union_right _ (mem_realE.2 (mem_image.2 ⟨j, (I.S.mem_selv ω j).2 ⟨?_, p⟩, pj⟩))
        rw [lj]; exact hj
    -- the whole component is already there
    have compK : ∀ e ∈ H, ∀ a ∈ e, Reach H u a → e ∈ K := by
      intro e he a ae ra
      rw [hK]
      unfold cK
      rw [← hw, state]
      rcases mem_union.1 he with eM | eR'
      · exact mem_union_left _ (mem_union_left _ eM)
      have ec : InComp H u e := ⟨a, ae, ra⟩
      have la : cond s (k emax.out.1 ≤ k a) (k a ≤ k emax.out.1) := best e eR' ec _ out1 a ae
      have le : cond s (rmax ≤ lv a) (lv a ≤ rmax) := by
        cases s
        exacts [klv _ _ la, klv _ _ la]
      by_cases q : lv a = rmax
      · -- an edge of extreme rank touches an announced double hole
        have ebest : ∀ e' ∈ R, InComp H u e' → ∀ a' ∈ e, ∀ b ∈ e', cond s (k a' ≤ k b) (k b ≤ k a') := by
          intro e' he' ic a' ae' b be
          have k1 : k a' = k a := (same e eR' a' ae' a ae).2
          have k2 : k a = k emax.out.1 := by
            have h1 : k a ≤ k emax.out.1 := not_lt.1 fun c => by
              have := (I.lvlt _ _).2 c
              change rmax < lv a at this
              rw [q] at this
              exact lt_irrefl _ this
            have h2 : k emax.out.1 ≤ k a := not_lt.1 fun c => by
              have := (I.lvlt _ _).2 c
              change lv a < rmax at this
              rw [q] at this
              exact lt_irrefl _ this
            exact le_antisymm h1 h2
          rw [k1, k2]
          exact best e' he' ic _ out1 b be
        obtain ⟨-, h', he', hp', dh'⟩ := extreme e eR' ec ebest
        have h'c : Reach H u h' := compE e he a ae ra h' he'
        have h'A : h' ∈ A := mem_filter.2 ⟨mem_univ _, h'c, hp', dh', (same e eR' h' he' a ae).1.trans q⟩
        have le' : (f h' h'A).val ≤ t.val := by
          have := mx h' h'A
          simpa only [hval, dif_pos h'A, dif_pos zA] using this
        have an' := fa h' h'A
        obtain ⟨j, pj, pr⟩ : ∃ j, I.S.F.pe j = Sym2.map Sum.inl e ∧
            (cst (ru I.S.m) RS.init w (t.val + 1)).s.pres j = some true := by
          have lh : lv h' = rmax := (mem_filter.1 h'A).2.2.2.2
          have zword : I.word ω (I.S.lv (.inl h')) h' = w := by
            change I.word ω (lv h') h' = w
            rw [lh]
            unfold Inst.word
            cases s <;> simp at hp'
            · rw [if_neg hp']; rfl
            · rw [if_pos hp']; rfl
          have := I.contacts poss h' (f h' h'A) (by rw [zword]; exact an') (mem_realE.1 eR')
            (Sym2.mem_map.2 ⟨h', he', rfl⟩) t.val le' t.isLt
          rwa [zword] at this
        refine mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, ⟨j, pr, pj⟩, h', he', dh'.1,
          mem_union.2 ?_⟩))
        have t0 : (f h' h'A).val ≠ 0 := (fE h' h'A).1
        exact ann_mem I.S.m w (f h' h'A).isLt t0 an' _ (by omega)
      · refine mem_union_right _ (I.mem_befE.2 ⟨lv a, ?_, ?_⟩)
        · unfold Farther
          cases s
          exacts [lt_of_le_of_ne le q, lt_of_le_of_ne le (Ne.symm q)]
        obtain ⟨j, hj, pn, pj⟩ := I.mem_outG_at (v := .inl a) (Sym2.mem_map.2 ⟨a, ae, rfl⟩) (mem_realE.1 eR')
        refine ⟨j, hj, ?_, pn, pj⟩
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 pn
        have : (.inl a : V n ⊕ V n) ∈ I.S.F.pe j := by rw [pj]; exact Sym2.mem_map.2 ⟨a, ae, rfl⟩
        rw [I.S.F.pe_of hy] at this
        rcases Sym2.mem_iff.1 this with c | c
        · change I.S.lv j = I.S.lv (.inl a)
          rw [← c]
        · change I.S.lv j = I.S.lv (.inl a)
          rw [I.S.hlv j y hy, ← c]
    have reachK : ∀ z, Reach H u z → Reach K u z := by
      intro z hz
      obtain ⟨p⟩ := hz
      have edges : ∀ e ∈ p.edges, e ∈ (edgeGraph K).edgeSet := by
        have gen : ∀ {a b : V n} (p : (edgeGraph H).Walk a b), Reach H u a →
            ∀ e ∈ p.edges, e ∈ (edgeGraph K).edgeSet := by
          intro a b p
          induction p with
          | nil => intro _ e he; exact absurd he List.not_mem_nil
          | cons h p ih =>
            intro ra e he
            obtain ⟨m, ne⟩ := edgeGraph_adj.1 h
            rcases List.mem_cons.1 (Walk.edges_cons h p ▸ he) with c | c
            · rw [c, mem_edgeSet]
              exact edgeGraph_adj.2 ⟨compK _ m _ (Sym2.mem_mk_left _ _) ra, ne⟩
            · exact ih (ra.trans h.reachable) e c
        exact gen p (SimpleGraph.Reachable.refl u : Reach H u u)
      exact ⟨p.transfer (edgeGraph K) edges⟩
    have degK : ∀ z, Reach H u z → deg H z = 1 → deg K z = 1 := by
      intro z rz d
      have e : K.filter (fun e => z ∈ e) = H.filter fun e => z ∈ e := by
        refine Finset.Subset.antisymm (filter_subset_filter _ KH) fun e he => ?_
        rw [mem_filter] at he ⊢
        exact ⟨compK e he.1 z he.2 rz, he.2⟩
      unfold deg at d ⊢
      rw [e]; exact d
    have pos := rk_pos_of_rp (I.fam s rmax) I.S.es I.S.m I.S.Δ I.S.Δ0 I.S.Δ1 pw t
    refine ⟨I.ps s rmax t, (I.chordTest_at u v s rmax t ω).2 ?_⟩
    have letter : ω (I.ps s rmax t) = w t := by
      rw [hw]
      cases s <;> rfl
    rw [letter]
    refine ⟨fE z zA, rfar, pos, z, ⟨fa z zA, fun c => absurd c su, fun _ => ?_⟩⟩
    refine ⟨zh, fun e he => HL e (KH he), fun y => ?_, ⟨uv, degK u (SimpleGraph.Reachable.refl u : Reach H u u) du, degK v ruv dv,
      reachK v ruv⟩, reachK z rz⟩
    refine le_trans (card_le_card (filter_subset_filter _ KH)) (Hd y)

end Inst

end Combined.Draw
