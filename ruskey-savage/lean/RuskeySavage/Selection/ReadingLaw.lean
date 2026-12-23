module

public import RuskeySavage.Selection.Completion

@[expose] public section

/-!
# The reading selects with the tree law, and announces every double once

The reading of `RuskeySavage/Selection/Signals.lean` only reveals the independent hidden variables `pick`, `coin` in
an adaptive
order. We prove (`SForest.reading_law`): running the preparations bottom up and then the local decisions
parents first, the pair (selected edges, set of announced doubles) has the law of
(`takenSet P C`, `dblSet P C`) where `P`, `C` are drawn from the product law and `takenSet`, `dblSet` are
deterministic. The announced list has no repetition, and the guard of `step` is never active.
`SForest.takenSet_law` gives the product formula for the law of the selection.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw.SForest

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (F : SForest V)

/-! ## The deterministic selection -/

/-- The state of the edge to the child `j` of `v`, `a` being the state of the parent edge of `v`. -/
noncomputable def outv (v : V) (a : Bool) (x : Option V) (c : Bool) (j : V) : Bool :=
  if 0 < F.q v then (if a then c && decide (x = some j) else decide (x = some j))
  else (if a then false else decide (x = some j))

/-- Is the parent edge of `j` selected when the hidden variables are `P`, `C`? -/
noncomputable def taken (P : V → Option V) (C : V → Bool) (j : V) : Bool :=
  match h : F.par j with
  | none => false
  | some u => F.outv u (taken P C u) (P u) (C u) j
termination_by F.depth j
decreasing_by have := F.depth_par j u h; omega

lemma taken_root (P : V → Option V) (C : V → Bool) {j : V} (h : F.par j = none) :
    F.taken P C j = false := by
  rw [taken]; split <;> simp_all

lemma taken_child (P : V → Option V) (C : V → Bool) {j u : V} (h : F.par j = some u) :
    F.taken P C j = F.outv u (F.taken P C u) (P u) (C u) j := by
  rw [taken]; split <;> simp_all

noncomputable def takenSet (P : V → Option V) (C : V → Bool) : Finset V :=
  univ.filter fun j => F.taken P C j = true

/-- The regular vertices of `P` that take two edges. -/
noncomputable def dblSet (P : V → Option V) (C : V → Bool) : Finset V :=
  univ.filter fun h => F.isP h = true ∧ 0 < F.q h ∧ F.taken P C h = true ∧ C h = true

/-! ## Consistency of the states -/

/-- The decided edges are those of every completion. -/
structure Good (s : State V) : Prop where
  cons : ∀ P C, Agrees s P C → ∀ j b, s.pres j = some b → F.taken P C j = b
  kids : ∀ v, s.done v = true → ∀ j, F.par j = some v → s.pres j ≠ none
  up : ∀ v, s.done v = true → F.par v = none ∨ s.pres v ≠ none
  coinq : ∀ v, s.coin v ≠ none → 0 < F.q v ∧ s.pres v = some true
  coind : ∀ v, s.done v = true → 0 < F.q v → s.pres v = some true → s.coin v ≠ none

structure Le (s s' : State V) : Prop where
  pick : ∀ v x, s.pick v = some x → s'.pick v = some x
  coin : ∀ v y, s.coin v = some y → s'.coin v = some y
  pres : ∀ j b, s.pres j = some b → s'.pres j = some b

lemma Le.refl (s : State V) : Le s s := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

lemma Le.trans {s t u : State V} (a : Le s t) (b : Le t u) : Le s u :=
  ⟨fun v x h => b.pick v x (a.pick v x h), fun v x h => b.coin v x (a.coin v x h),
    fun v x h => b.pres v x (a.pres v x h)⟩

lemma Le.agrees {s t : State V} (a : Le s t) {P : V → Option V} {C : V → Bool} (h : Agrees t P C) :
    Agrees s P C :=
  ⟨fun v x q => h.1 v x (a.pick v x q), fun v x q => h.2 v x (a.coin v x q)⟩

lemma good_init : F.Good init := by
  refine ⟨fun _ _ _ j b h => ?_, fun v h => ?_, fun v h => ?_, fun v h => ?_, fun v h => ?_⟩
  · simp [init] at h
  · simp [init] at h
  · simp [init] at h
  · simp [init] at h
  · simp [init] at h

/-- Revealing some `pick` keeps the consistency. -/
lemma good_pick {s t : State V} (G : F.Good s) (hp : ∀ v x, s.pick v = some x → t.pick v = some x)
    (pr : t.pres = s.pres) (co : t.coin = s.coin) (dn : t.done = s.done) : F.Good t ∧ Le s t := by
  have le : Le s t := ⟨hp, fun v y h => by rw [co]; exact h, fun j b h => by rw [pr]; exact h⟩
  refine ⟨⟨fun P C a j b h => G.cons P C (le.agrees a) j b (by rwa [pr] at h), ?_, ?_, ?_, ?_⟩, le⟩
  · intro v h; rw [dn] at h; rw [pr]; exact G.kids v h
  · intro v h; rw [dn] at h; rw [pr]; exact G.up v h
  · intro v h; rw [co] at h; rw [pr]; exact G.coinq v h
  · intro v h; rw [dn] at h; rw [co, pr]; exact G.coind v h

/-- The state of the parent edge of `v` is `a`. -/
def Par (v : V) (a : Bool) (s : State V) : Prop := (F.par v = none ∧ a = false) ∨ s.pres v = some a

lemma good_mark {s t : State V} {v : V} {a : Bool} {f : V → Bool} (G : F.Good s) (hp : F.Par v a s)
    (nd : s.done v = false) (pr : t.pres = s.pres) (dn : t.done = s.done)
    (pk : ∀ u x, s.pick u = some x → t.pick u = some x)
    (co : ∀ u, u ≠ v → t.coin u = s.coin u) (cv0 : s.coin v = none)
    (cv : (t.coin v = none ∧ ¬ (0 < F.q v ∧ a = true)) ∨ (t.coin v ≠ none ∧ 0 < F.q v ∧ a = true))
    (hf : ∀ P C, Agrees t P C → ∀ j, F.par j = some v → f j = F.outv v a (P v) (C v) j) :
    F.Good (F.mark t v f) ∧ Le s (F.mark t v f) := by
  have coin_le : ∀ u y, s.coin u = some y → t.coin u = some y := by
    intro u y h
    rcases eq_or_ne u v with c | c
    · rw [c, cv0] at h; exact absurd h (by simp)
    · rw [co u c]; exact h
  have le0 : Le s t := ⟨pk, coin_le, fun j b h => by rw [pr]; exact h⟩
  -- the parent edge of `v` in the completions
  have tv : ∀ P C, Agrees s P C → F.taken P C v = a := by
    intro P C h
    rcases hp with ⟨r, e⟩ | e
    · rw [F.taken_root P C r, e]
    · exact G.cons P C h v a e
  have tkid : ∀ P C, Agrees t P C → ∀ j, F.par j = some v → F.taken P C j = f j := by
    intro P C h j hj
    rw [F.taken_child P C hj, tv P C (le0.agrees h), hf P C h j hj]
  have presm : ∀ j, (F.mark t v f).pres j = if F.par j = some v then some (f j) else s.pres j := by
    intro j; rw [F.mark_pres, pr]
  have ple : ∀ j b, s.pres j = some b → (F.mark t v f).pres j = some b := by
    intro j b h
    rw [presm]
    split_ifs with c
    · obtain ⟨P, C, ag⟩ := agrees_exists t
      rw [← tkid P C ag j c, G.cons P C (le0.agrees ag) j b h]
    · exact h
  have le : Le s (F.mark t v f) := ⟨pk, coin_le, ple⟩
  have pne : ∀ j, s.pres j ≠ none → (F.mark t v f).pres j ≠ none := by
    intro j h
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
    rw [ple j b hb]; simp
  have done_m : ∀ u, (F.mark t v f).done u = true → u = v ∨ (u ≠ v ∧ s.done u = true) := by
    intro u h
    rcases eq_or_ne u v with c | c
    · exact Or.inl c
    · refine Or.inr ⟨c, ?_⟩
      change Function.update t.done v true u = true at h
      rwa [Function.update_of_ne c, dn] at h
  have self : F.par v ≠ some v := by
    intro c; have := F.depth_par v v c; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, le⟩
  · intro P C ag j b h
    have agt : Agrees t P C := ag
    rw [presm] at h
    split_ifs at h with c
    · rw [tkid P C agt j c]; exact Option.some.inj h
    · exact G.cons P C (le0.agrees agt) j b h
  · intro u h j hj
    rcases done_m u h with c | ⟨-, d⟩
    · rw [presm, if_pos (c ▸ hj)]; simp
    · exact pne j (G.kids u d j hj)
  · intro u h
    rcases done_m u h with c | ⟨-, d⟩
    · subst c
      rcases hp with ⟨r, -⟩ | e
      · exact Or.inl r
      · exact Or.inr (pne u (by rw [e]; simp))
    · exact (G.up u d).imp_right (pne u)
  · intro u h
    change t.coin u ≠ none at h
    rcases eq_or_ne u v with c | c
    · subst c
      rcases cv with ⟨c1, -⟩ | ⟨-, q, at'⟩
      · exact absurd c1 h
      refine ⟨q, ple u true ?_⟩
      rcases hp with ⟨-, e⟩ | e
      · rw [at'] at e; exact Bool.noConfusion e
      · rw [e, at']
    · rw [co u c] at h
      exact ⟨(G.coinq u h).1, ple u true (G.coinq u h).2⟩
  · intro u h q hu
    change t.coin u ≠ none
    rcases done_m u h with c | ⟨c, d⟩
    · subst c
      rw [presm, if_neg self] at hu
      have at' : a = true := by
        obtain ⟨P, C, ag⟩ := agrees_exists s
        rw [← tv P C ag]; exact G.cons P C ag u true hu
      rcases cv with ⟨-, n⟩ | ⟨c1, -⟩
      · exact absurd ⟨q, at'⟩ n
      · exact c1
    · rw [co u c]
      have old : s.pres u = some true := by
        rcases G.up u d with r | ne
        · rw [presm, if_neg (by rw [r]; simp)] at hu; exact hu
        · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 ne
          rw [ple u b hb] at hu; rw [hb]; exact hu
      exact G.coind u d q old

/-! ## Reading keeps the revealed values -/

lemma qPick_keep (v : V) (s : State V) : ∀ r ∈ F.qPick v s,
    ∀ u x, s.pick u = some x → r.2.2.pick u = some x := by
  intro r hr u x h
  rcases eq_or_ne u v with c | c
  · subst c
    have : F.qPick u s = Dist.pure (x, s) := by unfold qPick; rw [h]
    rw [this] at hr
    simp only [Dist.pure, List.mem_singleton] at hr
    rw [hr]; exact h
  · rw [(F.qPick_spec v s r hr).other u c]; exact h

lemma qCoin_val (v : V) (s : State V) : ∀ r ∈ F.qCoin v s, r.2.2.coin v = some r.2.1 := by
  intro r hr
  unfold qCoin at hr
  split at hr
  · rename_i x hx
    simp only [Dist.pure, List.mem_singleton] at hr
    subst hr; exact hx
  · obtain ⟨x, -, c, hc, e⟩ := Dist.mem_bind hr
    simp only [Dist.pure, List.mem_singleton] at hc
    subst hc
    rw [e]; simp

lemma step_good {v : V} {a : Bool} {s : State V} (G : F.Good s) (hp : F.Par v a s) (nd : s.done v = false)
    (cv : s.coin v = none) (guard : F.isP v = true → 0 < F.q v → s.pick v ≠ none) :
    ∀ r ∈ F.step v a s, F.Good r.2.2 ∧ Le s r.2.2 ∧
      (r.2.1 = true ↔ F.isP v = true ∧ r.2.2.coin v = some true) ∧
      (∀ u, u ≠ v → r.2.2.coin u = s.coin u) := by
  intro r hr
  unfold step at hr
  split_ifs at hr with hq hg ha ha
  · exact absurd hg.2 (guard hg.1 hq)
  · obtain ⟨b, hb, c, hc, e⟩ := Dist.mem_bind hr
    have p := F.qPick_spec v s b hb
    obtain ⟨d, hd, f, hf, e'⟩ := Dist.mem_bind hc
    have k := F.qCoin_spec v b.2.2 d hd
    have kv := F.qCoin_val v b.2.2 d hd
    simp only [Dist.pure, List.mem_singleton] at hf
    subst hf
    have co : ∀ u, u ≠ v → d.2.2.coin u = s.coin u := fun u hu => by rw [k.other u hu, p.coin]
    have G' := F.good_mark (t := d.2.2) (f := fun j => d.2.1 && decide (b.2.1 = some j)) G hp nd
      (k.pres.trans p.pres) (k.done.trans p.done)
      (fun u x h => by rw [k.pick]; exact F.qPick_keep v s b hb u x h) co cv
      (Or.inr ⟨by rw [kv]; simp, hq, ha⟩)
      (fun P C ag j _ => by
        have e1 : P v = b.2.1 := ag.1 v _ (by rw [k.pick]; exact p.val)
        have e2 : C v = d.2.1 := ag.2 v _ kv
        simp [outv, hq, ha, e1, e2])
    rw [e, e']
    refine ⟨G'.1, G'.2, ?_, co⟩
    change (F.isP v && d.2.1) = true ↔ F.isP v = true ∧ d.2.2.coin v = some true
    rw [kv, Bool.and_eq_true, Option.some.injEq]
  · obtain ⟨b, hb, c, hc, e⟩ := Dist.mem_bind hr
    have p := F.qPick_spec v s b hb
    simp only [Dist.pure, List.mem_singleton] at hc
    subst hc
    have co : ∀ u, u ≠ v → b.2.2.coin u = s.coin u := fun u _ => by rw [p.coin]
    have cb : b.2.2.coin v = none := by rw [p.coin]; exact cv
    have G' := F.good_mark (t := b.2.2) (f := fun j => decide (b.2.1 = some j)) G hp nd p.pres p.done
      (F.qPick_keep v s b hb) co cv (Or.inl ⟨cb, fun h => ha h.2⟩)
      (fun P C ag j _ => by
        have e1 : P v = b.2.1 := ag.1 v _ p.val
        simp [outv, hq, ha, e1])
    rw [e]
    refine ⟨G'.1, G'.2, ?_, co⟩
    change false = true ↔ F.isP v = true ∧ b.2.2.coin v = some true
    simp [cb]
  · simp only [Dist.pure, List.mem_singleton] at hr
    subst hr
    have G' := F.good_mark (t := s) (f := fun _ => false) G hp nd rfl rfl (fun _ _ h => h)
      (fun _ _ => rfl) cv (Or.inl ⟨cv, fun h => hq h.1⟩)
      (fun P C _ j _ => by simp [outv, hq, ha])
    refine ⟨G'.1, G'.2, ?_, fun _ _ => rfl⟩
    change false = true ↔ F.isP v = true ∧ s.coin v = some true
    simp [cv]
  · obtain ⟨b, hb, c, hc, e⟩ := Dist.mem_bind hr
    have p := F.qPick_spec v s b hb
    simp only [Dist.pure, List.mem_singleton] at hc
    subst hc
    have co : ∀ u, u ≠ v → b.2.2.coin u = s.coin u := fun u _ => by rw [p.coin]
    have cb : b.2.2.coin v = none := by rw [p.coin]; exact cv
    have G' := F.good_mark (t := b.2.2) (f := fun j => decide (b.2.1 = some j)) G hp nd p.pres p.done
      (F.qPick_keep v s b hb) co cv (Or.inl ⟨cb, fun h => hq h.1⟩)
      (fun P C ag j _ => by
        have e1 : P v = b.2.1 := ag.1 v _ p.val
        simp [outv, hq, ha, e1])
    rw [e]
    refine ⟨G'.1, G'.2, ?_, co⟩
    change false = true ↔ F.isP v = true ∧ b.2.2.coin v = some true
    simp [cb]

/-- The regular vertices of `P` at depth at least that of `v` are prepared. -/
def Prepared (s : State V) (v : V) : Prop :=
  ∀ u, F.depth v ≤ F.depth u → F.isP u = true → 0 < F.q u → s.pick u ≠ none

lemma pick_ne {s t : State V} (le : Le s t) {u : V} (h : s.pick u ≠ none) : t.pick u ≠ none := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
  rw [le.pick u x hx]; simp

/-- What a trial does: it stays consistent and announces exactly the newly drawn double of `P`. -/
structure Did (s : State V) (o : Out V) : Prop where
  good : F.Good o.st
  le : Le s o.st
  ann : ∀ h, o.ann = some h ↔ F.isP h = true ∧ o.st.coin h = some true ∧ s.coin h ≠ some true

lemma chain_good (n : ℕ) : ∀ (v : V) (a : Bool) (s : State V), F.fuel ≤ n + F.depth v → F.Ready v s →
    F.Good s → F.Par v a s → F.Prepared s v → ∀ o ∈ F.chain n v a s,
      F.Did s o.2 ∧ (∀ u, F.depth u < F.depth v → o.2.st.coin u = s.coin u) := by
  induction n with
  | zero =>
    intro v a s hn
    have := F.depth_lt_fuel v
    omega
  | succ n ih =>
    intro v a s hn r G hp pre o ho
    obtain ⟨b, hb, c, hc, e⟩ := Dist.mem_bind ho
    have S := F.step_spec v a s b hb
    have cv : s.coin v = none := r.inv.coin v r.fresh
    obtain ⟨G1, le1, ann1, co1⟩ := F.step_good G hp r.fresh cv (fun h q => pre v le_rfl h q) b hb
    have other : ∀ h, h ≠ v → ¬ (b.2.2.coin h = some true ∧ s.coin h ≠ some true) := by
      intro h ne q
      exact q.2 (by rw [← co1 h ne]; exact q.1)
    have shallow : ∀ u, F.depth u < F.depth v → b.2.2.coin u = s.coin u :=
      fun u hu => co1 u (fun c => by rw [c] at hu; omega)
    split_ifs at hc with hann
    · simp only [Dist.pure, List.mem_singleton] at hc
      subst hc
      rw [e]
      refine ⟨⟨G1, le1, fun h => ?_⟩, shallow⟩
      change some v = some h ↔ F.isP h = true ∧ b.2.2.coin h = some true ∧ s.coin h ≠ some true
      rw [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨(ann1.1 hann).1, (ann1.1 hann).2, by rw [cv]; simp⟩
      · rintro ⟨-, h2⟩
        by_contra ne
        exact other h (Ne.symm ne) h2
    · have no : ∀ h, ¬ (F.isP h = true ∧ b.2.2.coin h = some true ∧ s.coin h ≠ some true) := by
        rintro h ⟨h1, h2⟩
        rcases eq_or_ne h v with c | c
        · subst c; exact hann (ann1.2 ⟨h1, h2.1⟩)
        · exact other h c h2
      split at hc
      · simp only [Dist.pure, List.mem_singleton] at hc
        subst hc
        rw [e]
        refine ⟨⟨G1, le1, fun h => ?_⟩, shallow⟩
        change none = some h ↔ _
        exact ⟨fun c => by simp at c, fun c => (no h c).elim⟩
      · rename_i j hx
        obtain ⟨p, hp', c1, hc1, e1⟩ := Dist.mem_bind hc
        simp only [Dist.pure, List.mem_singleton] at hc1
        subst hc1
        obtain ⟨hj, sj, -⟩ := F.nxt_spec hx
        have dj := F.depth_par j v hj
        obtain ⟨D, sh⟩ := ih j (F.isP j) b.2.2 (by omega) (F.ready_next S r hx) G1 (Or.inr sj.1)
          (fun u hu h q => pick_ne le1 (pre u (by omega) h q)) p hp'
        rw [e, e1]
        refine ⟨⟨D.good, le1.trans D.le, fun h => ?_⟩, fun u hu => ?_⟩
        · change p.2.ann = some h ↔ F.isP h = true ∧ p.2.st.coin h = some true ∧ s.coin h ≠ some true
          rw [D.ann h]
          rcases eq_or_ne h v with c | c
          · subst c
            have same : p.2.st.coin h = b.2.2.coin h := sh h (by omega)
            rw [same]
            constructor
            · rintro ⟨-, h2, h3⟩; exact absurd h2 h3
            · intro k; exact (no h k).elim
          · rw [co1 h c]
        · change p.2.st.coin u = s.coin u
          rw [sh u (by omega), shallow u hu]

/-- The precondition of a trial. -/
def Pre (s : State V) : Trial V → Prop
  | .prep h => ∀ u, F.depth h < F.depth u → F.isP u = true → 0 < F.q u → s.pick u ≠ none
  | .loc _ => ∀ u, F.isP u = true → 0 < F.q u → s.pick u ≠ none

/-- What a trial achieves. -/
def Post (s : State V) : Trial V → State V → Prop
  | .prep h, t => F.isP h = true → 0 < F.q h → t.pick h ≠ none
  | .loc v, t => (F.par v = none ∨ s.pres v ≠ none) → t.done v = true

lemma run_good (s : State V) (J : F.Inv none s) (G : F.Good s) (e : Trial V) (pre : F.Pre s e) :
    ∀ o ∈ F.run s e, F.Did s o.2 ∧ F.Post s e o.2.st := by
  intro o ho
  have silent : ∀ t : State V, F.Good t → Le s t → t.coin = s.coin → F.Did s ⟨t, [], none⟩ := by
    intro t Gt le co
    refine ⟨Gt, le, fun h => ?_⟩
    change none = some h ↔ F.isP h = true ∧ t.coin h = some true ∧ s.coin h ≠ some true
    rw [co]
    exact ⟨fun c => by simp at c, fun c => absurd c.2.1 c.2.2⟩
  rcases e with h | v
  · simp only [run] at ho
    split_ifs at ho with c
    · obtain ⟨p, hp, c1, hc1, e1⟩ := Dist.mem_bind ho
      have P := F.qPick_spec h s p hp
      obtain ⟨G1, le1⟩ := F.good_pick (t := p.2.2) G (F.qPick_keep h s p hp) P.pres P.coin P.done
      have got : p.2.2.pick h ≠ none := by rw [P.val]; simp
      split_ifs at hc1 with hz
      · obtain ⟨q, hq', c2, hc2, e2⟩ := Dist.mem_bind hc1
        simp only [Dist.pure, List.mem_singleton] at hc2
        subst hc2
        set z := hz.choose with zdef
        obtain ⟨hz1, hz2, hz3, hz4⟩ := hz.choose_spec
        rw [← zdef] at hz1 hz2 hz3 hz4
        set t : State V := { p.2.2 with pres := Function.update p.2.2.pres z (some false) } with tdef
        have tz : ∀ P' C', Agrees p.2.2 P' C' → F.taken P' C' z = false := by
          intro P' C' ag
          rw [F.taken_child P' C' hz1]
          have e3 : P' h = p.2.1 := ag.1 h _ P.val
          simp [outv, c.1, e3, hz3]
        have zfalse : ∀ b, p.2.2.pres z = some b → b = false := by
          intro b hb
          obtain ⟨P', C', ag⟩ := agrees_exists p.2.2
          rw [← G1.cons P' C' ag z b hb, tz P' C' ag]
        have other : ∀ j, j ≠ z → t.pres j = p.2.2.pres j := fun j ne => Function.update_of_ne ne _ _
        have atz : t.pres z = some false := Function.update_self _ _ _
        have le2 : Le p.2.2 t := by
          refine ⟨fun _ _ q => q, fun _ _ q => q, fun j b q => ?_⟩
          rcases eq_or_ne j z with cc | cc
          · rw [cc] at q ⊢; rw [atz, zfalse b q]
          · rw [other j cc]; exact q
        have pne : ∀ j, p.2.2.pres j ≠ none → t.pres j ≠ none := by
          intro j q
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 q
          rw [le2.pres j b hb]; simp
        have G2 : F.Good t := by
          refine ⟨?_, fun u hu j hj => pne j (G1.kids u hu j hj), fun u hu => (G1.up u hu).imp_right (pne u),
            fun u hu => ⟨(G1.coinq u hu).1, le2.pres u true (G1.coinq u hu).2⟩, ?_⟩
          · intro P' C' ag j b q
            have ag' : Agrees p.2.2 P' C' := ag
            rcases eq_or_ne j z with cc | cc
            · rw [cc] at q ⊢
              rw [atz, Option.some.injEq] at q
              rw [tz P' C' ag', q]
            · rw [other j cc] at q; exact G1.cons P' C' ag' j b q
          · intro u hu qu pu
            have ne : u ≠ z := by
              intro cc
              have : p.2.2.done z = true := cc ▸ hu
              rw [hz4] at this; exact Bool.noConfusion this
            rw [other u ne] at pu
            exact G1.coind u hu qu pu
        have rd := (F.ready_prep (d := p.2.1) J c.1 c.2.1 P hz1 hz2 hz3 hz4).1
        have dz := F.depth_par z h hz1
        have pre2 : F.Prepared t z := fun u hu a b =>
          pick_ne (le1.trans le2) (pre u (by omega) a b)
        obtain ⟨D, -⟩ := F.chain_good F.fuel z false t (by omega) rd G2 (Or.inr atz) pre2 q hq'
        rw [e1, e2]
        refine ⟨⟨D.good, (le1.trans le2).trans D.le, fun h' => ?_⟩, fun _ _ => ?_⟩
        · change q.2.ann = some h' ↔ F.isP h' = true ∧ q.2.st.coin h' = some true ∧ s.coin h' ≠ some true
          rw [D.ann h', show t.coin = s.coin from P.coin]
        · exact pick_ne (le2.trans D.le) got
      · simp only [Dist.pure, List.mem_singleton] at hc1
        subst hc1
        rw [e1]
        exact ⟨silent _ G1 le1 P.coin, fun _ _ => got⟩
    · simp only [Dist.pure, List.mem_singleton] at ho
      subst ho
      refine ⟨silent _ G (Le.refl s) rfl, fun a b => ?_⟩
      exact fun k => c ⟨b, a, k⟩
  · simp only [run] at ho
    by_cases d : s.done v = false
    swap
    · rw [if_neg d] at ho
      simp only [Dist.pure, List.mem_singleton] at ho
      subst ho
      exact ⟨silent _ G (Le.refl s) rfl, fun _ => by simpa using d⟩
    rw [if_pos d] at ho
    cases ha : (if F.par v = none then some false else s.pres v) with
    | none =>
      simp only [ha, Dist.pure, List.mem_singleton] at ho
      subst ho
      refine ⟨silent _ G (Le.refl s) rfl, fun k => ?_⟩
      split_ifs at ha with r
      exact ((k.resolve_left r) ha).elim
    | some a =>
      simp only [ha] at ho
      have hp : F.Par v a s := by
        split_ifs at ha with r
        · exact Or.inl ⟨r, (Option.some.inj ha).symm⟩
        · exact Or.inr ha
      have rd := F.ready_of_inv J d
      obtain ⟨D, -⟩ := F.chain_good F.fuel v a s (by omega) rd G hp (fun u _ => pre u) o ho
      exact ⟨D, fun _ => F.chain_done F.fuel v a s (by omega) rd o ho⟩

/-! ## A whole reading -/

/-- A sequence of trials, with the list of the announced doubles. -/
noncomputable def runAll : List (Trial V) → State V → List (ℝ × (State V × List V))
  | [], s => Dist.pure (s, [])
  | e :: es, s => Dist.bind (F.run s e) fun o =>
      Dist.bind (runAll es o.st) fun r => Dist.pure (r.1, o.ann.toList ++ r.2)

lemma nn_runAll (es : List (Trial V)) : ∀ s, Dist.NN (F.runAll es s) := by
  induction es with
  | nil => intro s; exact Dist.nn_pure _
  | cons e es ih =>
    intro s
    exact Dist.nn_bind (F.nn_run s e) fun _ _ => Dist.nn_bind (ih _) fun _ _ => Dist.nn_pure _

lemma compl_runAll (g : (V → Option V) → (V → Bool) → ℝ) (es : List (Trial V)) : ∀ s,
    Dist.ex (F.runAll es s) (fun r => F.compl r.1 g) = F.compl s g := by
  induction es with
  | nil => intro s; exact Dist.ex_pure _ _
  | cons e es ih =>
    intro s
    change Dist.ex (Dist.bind (F.run s e) _) _ = _
    rw [Dist.ex_bind, ← F.compl_run g s e]
    refine Dist.ex_congr fun o _ => ?_
    rw [Dist.ex_bind]
    simp only [Dist.ex_pure]
    exact ih _

lemma mem_runAll_cons {e : Trial V} {es : List (Trial V)} {s : State V} {r : ℝ × (State V × List V)}
    (h : r ∈ F.runAll (e :: es) s) :
    ∃ o ∈ F.run s e, ∃ t ∈ F.runAll es o.2.st, r.2 = (t.2.1, o.2.ann.toList ++ t.2.2) := by
  obtain ⟨o, ho, c, hc, e1⟩ := Dist.mem_bind h
  obtain ⟨t, ht, c', hc', e2⟩ := Dist.mem_bind hc
  simp only [Dist.pure, List.mem_singleton] at hc'
  subst hc'
  exact ⟨o, ho, t, ht, e1.trans e2⟩

/-- The summary of a part of a reading. -/
structure Ran (s t : State V) (l : List V) : Prop where
  inv : F.Inv none t
  good : F.Good t
  le : Le s t
  nodup : l.Nodup
  mem : ∀ h, h ∈ l ↔ F.isP h = true ∧ t.coin h = some true ∧ s.coin h ≠ some true

lemma ran_nil {s : State V} (J : F.Inv none s) (G : F.Good s) : F.Ran s s [] :=
  ⟨J, G, Le.refl s, List.nodup_nil, fun h => ⟨fun c => absurd c List.not_mem_nil,
    fun c => absurd c.2.1 c.2.2⟩⟩

lemma ran_cons {s : State V} {o : Out V} {t : State V} {l : List V} (D : F.Did s o)
    (R : F.Ran o.st t l) : F.Ran s t (o.ann.toList ++ l) := by
  have up : ∀ h, o.st.coin h = some true → t.coin h = some true := fun h q => R.le.coin h _ q
  have up0 : ∀ h, s.coin h = some true → o.st.coin h = some true := fun h q => D.le.coin h _ q
  refine ⟨R.inv, R.good, D.le.trans R.le, ?_, fun h => ?_⟩
  · refine List.Nodup.append ?_ R.nodup ?_
    · cases o.ann <;> simp
    · intro x hx hl
      rw [Option.mem_toList] at hx
      exact ((R.mem x).1 hl).2.2 ((D.ann x).1 hx).2.1
  · rw [List.mem_append, Option.mem_toList, R.mem h]
    change o.ann = some h ∨ _ ↔ _
    rw [D.ann h]
    constructor
    · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
      · exact ⟨a, up h b, c⟩
      · exact ⟨a, b, fun q => c (up0 h q)⟩
    · rintro ⟨a, b, c⟩
      by_cases q : o.st.coin h = some true
      · exact Or.inl ⟨a, q, c⟩
      · exact Or.inr ⟨a, b, q⟩

/-- The preparations, bottom up, prepare every regular vertex of `P`. -/
lemma run_preps (l : List V) : ∀ (s : State V), F.Inv none s → F.Good s →
    l.Pairwise (fun a b => F.depth b ≤ F.depth a) →
    (∀ u, F.isP u = true → 0 < F.q u → u ∈ l ∨ s.pick u ≠ none) →
    ∀ r ∈ F.runAll (l.map Trial.prep) s,
      F.Ran s r.2.1 r.2.2 ∧ (∀ u, F.isP u = true → 0 < F.q u → r.2.1.pick u ≠ none) := by
  induction l with
  | nil =>
    intro s J G _ all r hr
    simp only [List.map_nil, runAll, Dist.pure, List.mem_singleton] at hr
    subst hr
    exact ⟨F.ran_nil J G, fun u a b => (all u a b).resolve_left List.not_mem_nil⟩
  | cons h l ih =>
    intro s J G sorted all r hr
    rw [List.map_cons] at hr
    obtain ⟨o, ho, t, ht, e⟩ := F.mem_runAll_cons hr
    obtain ⟨below, sorted'⟩ := List.pairwise_cons.1 sorted
    have pre : F.Pre s (.prep h) := by
      intro u du a b
      rcases all u a b with m | m
      · rcases List.mem_cons.1 m with c | c
        · rw [c] at du; omega
        · have := below u c; omega
      · exact m
    obtain ⟨D, post⟩ := F.run_good s J G _ pre o ho
    have J' := (F.run_spec s J _ o ho).1
    have all' : ∀ u, F.isP u = true → 0 < F.q u → u ∈ l ∨ o.2.st.pick u ≠ none := by
      intro u a b
      rcases all u a b with m | m
      · rcases List.mem_cons.1 m with c | c
        · subst c; exact Or.inr (post a b)
        · exact Or.inl c
      · exact Or.inr (pick_ne D.le m)
    obtain ⟨R, done⟩ := ih o.2.st J' D.good sorted' all' t ht
    rw [e]
    exact ⟨F.ran_cons D R, done⟩

/-- The local decisions, parents first, decide every vertex. -/
lemma run_locs (l : List V) : ∀ (s : State V), F.Inv none s → F.Good s →
    l.Pairwise (fun a b => F.depth a ≤ F.depth b) →
    (∀ u, F.isP u = true → 0 < F.q u → s.pick u ≠ none) → (∀ u, s.done u = true ∨ u ∈ l) →
    ∀ r ∈ F.runAll (l.map Trial.loc) s, F.Ran s r.2.1 r.2.2 ∧ (∀ u, r.2.1.done u = true) := by
  induction l with
  | nil =>
    intro s J G _ _ all r hr
    simp only [List.map_nil, runAll, Dist.pure, List.mem_singleton] at hr
    subst hr
    exact ⟨F.ran_nil J G, fun u => (all u).resolve_right List.not_mem_nil⟩
  | cons v l ih =>
    intro s J G sorted pk all r hr
    rw [List.map_cons] at hr
    obtain ⟨o, ho, t, ht, e⟩ := F.mem_runAll_cons hr
    obtain ⟨above, sorted'⟩ := List.pairwise_cons.1 sorted
    obtain ⟨D, post⟩ := F.run_good s J G (.loc v) pk o ho
    obtain ⟨J', E⟩ := F.run_spec s J (.loc v) o ho
    have known : F.par v = none ∨ s.pres v ≠ none := by
      cases hp : F.par v with
      | none => exact Or.inl rfl
      | some u =>
        have du := F.depth_par v u hp
        rcases all u with d | m
        · exact Or.inr (G.kids u d v hp)
        · rcases List.mem_cons.1 m with c | c
          · rw [c] at du; omega
          · have := above u c; omega
    have all' : ∀ u, o.2.st.done u = true ∨ u ∈ l := by
      intro u
      rcases all u with d | m
      · exact Or.inl (E.done u d)
      · rcases List.mem_cons.1 m with c | c
        · subst c; exact Or.inl (post known)
        · exact Or.inr c
    obtain ⟨R, done⟩ := ih o.2.st J' D.good sorted' (fun u a b => pick_ne D.le (pk u a b)) all' t ht
    rw [e]
    exact ⟨F.ran_cons D R, done⟩

lemma mem_runAll_append (a b : List (Trial V)) : ∀ (s : State V) (r : ℝ × (State V × List V)),
    r ∈ F.runAll (a ++ b) s → ∃ u ∈ F.runAll a s, ∃ t ∈ F.runAll b u.2.1, r.2 = (t.2.1, u.2.2 ++ t.2.2) := by
  induction a with
  | nil =>
    intro s r hr
    exact ⟨(1, (s, [])), by simp [runAll, Dist.pure], r, hr, by simp⟩
  | cons e a ih =>
    intro s r hr
    rw [List.cons_append] at hr
    obtain ⟨o, ho, t, ht, e1⟩ := F.mem_runAll_cons hr
    obtain ⟨u, hu, t', ht', e2⟩ := ih o.2.st t ht
    have m : (o.1 * (u.1 * 1), (u.2.1, o.2.ann.toList ++ u.2.2)) ∈ F.runAll (e :: a) s := by
      simp only [runAll, Dist.bind, Dist.pure, List.mem_flatMap, List.mem_map]
      exact ⟨o, ho, (u.1 * 1, (u.2.1, o.2.ann.toList ++ u.2.2)), ⟨u, hu, _, List.mem_singleton_self _, rfl⟩,
        rfl⟩
    refine ⟨_, m, t', ht', ?_⟩
    rw [e1, e2, List.append_assoc]

/-- The trials of a reading: the preparations in the order `up`, then the decisions in the order `down`. -/
def trials (up down : List V) : List (Trial V) := up.map .prep ++ down.map .loc

/-- Orders that are allowed: every vertex appears, deeper vertices first, resp. last. -/
structure Orders (up down : List V) : Prop where
  up_all : ∀ v, v ∈ up
  down_all : ∀ v, v ∈ down
  up_sorted : up.Pairwise (fun a b => F.depth b ≤ F.depth a)
  down_sorted : down.Pairwise (fun a b => F.depth a ≤ F.depth b)

lemma orders_exist : ∃ up down, F.Orders up down := by
  refine ⟨(univ : Finset V).toList.mergeSort (fun a b => decide (F.depth b ≤ F.depth a)),
    (univ : Finset V).toList.mergeSort (fun a b => decide (F.depth a ≤ F.depth b)),
    fun v => by simp, fun v => by simp, ?_, ?_⟩
  · refine (List.pairwise_mergeSort ?_ ?_ _).imp (fun h => of_decide_eq_true h)
    · intro a b c h1 h2
      simp only [decide_eq_true_eq] at h1 h2 ⊢; omega
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  · refine (List.pairwise_mergeSort ?_ ?_ _).imp (fun h => of_decide_eq_true h)
    · intro a b c h1 h2
      simp only [decide_eq_true_eq] at h1 h2 ⊢; omega
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

/-- The selected edges, read on a final state. -/
def sel (s : State V) : Finset V := univ.filter fun j => s.pres j = some true

/-- At the end of a reading the selection and the announced doubles are determined. -/
lemma reading_end {up down : List V} (O : F.Orders up down) :
    ∀ r ∈ F.runAll (trials up down) init, r.2.2.Nodup ∧
      ∀ P C, Agrees r.2.1 P C → F.takenSet P C = sel r.2.1 ∧ F.dblSet P C = r.2.2.toFinset := by
  intro r hr
  obtain ⟨u, hu, t, ht, e⟩ := F.mem_runAll_append _ _ _ r hr
  obtain ⟨R1, pk⟩ := F.run_preps up init F.inv_init F.good_init O.up_sorted
    (fun v _ _ => Or.inl (O.up_all v)) u hu
  obtain ⟨R2, done⟩ := F.run_locs down u.2.1 R1.inv R1.good O.down_sorted pk
    (fun v => Or.inr (O.down_all v)) t ht
  have R : F.Ran init r.2.1 r.2.2 := by
    rw [e]
    refine ⟨R2.inv, R2.good, R1.le.trans R2.le, List.Nodup.append R1.nodup R2.nodup ?_, fun h => ?_⟩
    · intro x h1 h2
      exact ((R2.mem x).1 h2).2.2 ((R1.mem x).1 h1).2.1
    · change h ∈ u.2.2 ++ t.2.2 ↔ _
      rw [List.mem_append, R1.mem h, R2.mem h]
      constructor
      · rintro (⟨a, b, -⟩ | ⟨a, b, -⟩)
        · exact ⟨a, R2.le.coin h _ b, by simp [init]⟩
        · exact ⟨a, b, by simp [init]⟩
      · rintro ⟨a, b, -⟩
        by_cases q : u.2.1.coin h = some true
        · exact Or.inl ⟨a, q, by simp [init]⟩
        · exact Or.inr ⟨a, b, q⟩
  have dn : ∀ v, r.2.1.done v = true := by rw [e]; exact done
  refine ⟨R.nodup, fun P C ag => ?_⟩
  have key : ∀ j, F.taken P C j = true ↔ r.2.1.pres j = some true := by
    intro j
    constructor
    · intro h
      cases hp : F.par j with
      | none => rw [F.taken_root P C hp] at h; exact Bool.noConfusion h
      | some v =>
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (R.good.kids v (dn v) j hp)
        rw [R.good.cons P C ag j b hb] at h
        rw [hb, h]
    · exact R.good.cons P C ag j true
  constructor
  · ext j
    simp [takenSet, sel, key]
  · ext h
    rw [dblSet, mem_filter, List.mem_toFinset, R.mem h]
    constructor
    · rintro ⟨-, a, q, t1, c⟩
      have p := (key h).1 t1
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (R.good.coind h (dn h) q p)
      have : y = true := (ag.2 h y hy).symm.trans c
      exact ⟨a, by rw [hy, this], by simp [init]⟩
    · rintro ⟨a, c, -⟩
      obtain ⟨q, p⟩ := R.good.coinq h (by rw [c]; simp)
      exact ⟨mem_univ _, a, q, (key h).2 p, ag.2 h true c⟩

/-- The weight of the hidden variables. -/
noncomputable def hw (P : V → Option V) (C : V → Bool) : ℝ :=
  (∏ v, F.muPick v (P v)) * ∏ v, F.muCoin v (C v)

lemma hw_nonneg (P : V → Option V) (C : V → Bool) : 0 ≤ F.hw P C :=
  mul_nonneg (prod_nonneg fun v _ => F.muPick_nonneg v _) (prod_nonneg fun v _ => F.muCoin_nonneg v _)

/-- **The law of a reading.** The selected edges and the announced doubles have the law given by the
independent hidden variables. -/
theorem reading_law {up down : List V} (O : F.Orders up down) (g : Finset V → Finset V → ℝ) :
    Dist.ex (F.runAll (trials up down) init) (fun r => g (sel r.1) r.2.toFinset) =
      ∑ P : V → Option V, ∑ C : V → Bool, F.hw P C * g (F.takenSet P C) (F.dblSet P C) := by
  have h0 : ∑ P : V → Option V, ∑ C : V → Bool, F.hw P C * g (F.takenSet P C) (F.dblSet P C) =
      F.compl init (fun P C => g (F.takenSet P C) (F.dblSet P C)) := rfl
  rw [h0, ← F.compl_runAll _ (trials up down) init]
  refine Dist.ex_congr fun r hr => ?_
  rw [F.compl_congr r.2.1 (h := fun _ _ => g (sel r.2.1) r.2.2.toFinset) fun P C ag => ?_, F.compl_const]
  obtain ⟨a, b⟩ := (F.reading_end O r hr).2 P C ag
  rw [a, b]

/-- **(ii) of the reading proposition**: once the designated child `d` of the regular vertex `h` is known, every
completion gives to `h` its parent edge alone, the edge to `d` alone, or both. -/
theorem designated_edges {h d : V} (hq : 0 < F.q h) (hd : F.par d = some h) (P : V → Option V)
    (C : V → Bool) (e : P h = some d) :
    (∀ j, F.par j = some h → F.taken P C j = true → j = d) ∧
      (F.taken P C h = true ∨ F.taken P C d = true) := by
  constructor
  · intro j hj t
    rw [F.taken_child P C hj] at t
    unfold outv at t
    rw [if_pos hq, e] at t
    split_ifs at t
    · rw [Bool.and_eq_true] at t
      exact (Option.some.inj (of_decide_eq_true t.2)).symm
    · exact (Option.some.inj (of_decide_eq_true t)).symm
  · by_cases t : F.taken P C h = true
    · exact Or.inl t
    · right
      rw [F.taken_child P C hd]
      simp [outv, hq, t, e]

/-! ## The product formula -/

/-- Probability that the decision of `u`, the state of its parent edge being `a`, takes exactly the children
in `S`. -/
noncomputable def kern (u : V) (a : Bool) (S : Finset V) : ℝ :=
  ∑ z : Option V × Bool, if ∀ j ∈ F.ch u, F.outv u a z.1 z.2 j = decide (j ∈ S)
    then F.muPick u z.1 * F.muCoin u z.2 else 0

lemma takenSet_eq (P : V → Option V) (C : V → Bool) {S : Finset V} (hS : ∀ j ∈ S, F.par j ≠ none) :
    F.takenSet P C = S ↔
      ∀ u, ∀ j ∈ F.ch u, F.outv u (decide (u ∈ S)) (P u) (C u) j = decide (j ∈ S) := by
  have mem : ∀ j, j ∈ F.takenSet P C ↔ F.taken P C j = true := fun j => by simp [takenSet]
  constructor
  · intro e u j hj
    have b : ∀ k, F.taken P C k = decide (k ∈ S) := by
      intro k
      rw [Bool.eq_iff_iff, decide_eq_true_iff, ← mem, e]
    rw [← b u, ← b j, F.taken_child P C (F.mem_ch.1 hj)]
  · intro h
    have b : ∀ n k, F.depth k = n → F.taken P C k = decide (k ∈ S) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro k hk
        cases hp : F.par k with
        | none =>
          rw [F.taken_root P C hp]
          exact (decide_eq_false fun c => hS k c hp).symm
        | some u =>
          have du := F.depth_par k u hp
          rw [F.taken_child P C hp, ih (F.depth u) (by omega) u rfl]
          exact h u k (F.mem_ch.2 hp)
    ext k
    rw [mem, b _ k rfl, decide_eq_true_iff]

/-- **The law of the selection** is the product of the local conditional laws. -/
theorem takenSet_law {S : Finset V} (hS : ∀ j ∈ S, F.par j ≠ none) :
    ∑ P : V → Option V, ∑ C : V → Bool, F.hw P C * (if F.takenSet P C = S then 1 else 0) =
      ∏ u, F.kern u (decide (u ∈ S)) S := by
  unfold kern
  rw [Fintype.prod_sum, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => Option V) (fun _ => Bool))
    _ _ fun z => ?_).symm
  change _ = F.hw (fun u => (z u).1) (fun u => (z u).2) *
    (if F.takenSet (fun u => (z u).1) (fun u => (z u).2) = S then 1 else 0)
  simp only [F.takenSet_eq _ _ hS, hw]
  split_ifs with h
  · rw [mul_one, ← prod_mul_distrib]
    exact prod_congr rfl fun u _ => by rw [if_pos (h u)]
  · rw [mul_zero]
    push Not at h
    obtain ⟨u, j, hj, ne⟩ := h
    exact prod_eq_zero (mem_univ u) (if_neg fun c => ne (c j hj))

end Combined.Draw.SForest
