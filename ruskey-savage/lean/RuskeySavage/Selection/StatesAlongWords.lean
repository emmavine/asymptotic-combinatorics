module

public import RuskeySavage.Selection.ReadingDanger

@[expose] public section

/-!
# The states along a word of positive mass

The state only grows (`trace`), and after a letter announcing `z` the parent edge of `z` is taken and the edges
to its children are decided.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SForest

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace SForest

variable (G : SForest V)

/-- A trial that announces `z` ends with `z` done. -/
lemma done_chain (z : V) (n : ℕ) : ∀ (v : V) (a : Bool) (s : State V), ∀ o ∈ G.chain n v a s,
    o.2.ann = some z → o.2.st.done z = true := by
  induction n with
  | zero =>
    intro v a s o ho h
    simp only [chain, Dist.pure, List.mem_singleton] at ho
    subst ho
    exact absurd h (by simp)
  | succ n ih =>
    intro v a s o ho h
    simp only [chain] at ho
    obtain ⟨r, hr, c, hc, e⟩ := Dist.mem_bind ho
    split_ifs at hc with told
    · simp only [Dist.pure, List.mem_singleton] at hc
      subst hc
      rw [e, Option.some.injEq] at h
      subst h
      rw [e]
      change r.2.2.done v = true
      rw [(G.step_spec v a s r hr).done, Function.update_self]
    · split at hc
      · simp only [Dist.pure, List.mem_singleton] at hc
        subst hc
        rw [e] at h
        exact absurd h (by simp)
      · obtain ⟨p, hp, c1, hc1, e1⟩ := Dist.mem_bind hc
        simp only [Dist.pure, List.mem_singleton] at hc1
        subst hc1
        rw [e, e1] at h ⊢
        exact ih _ _ _ p hp h

lemma done_run (z : V) (s : State V) (e : Trial V) : ∀ o ∈ G.run s e,
    o.2.ann = some z → o.2.st.done z = true := by
  intro o ho h
  rcases e with g | v
  · simp only [run] at ho
    split_ifs at ho with c
    · obtain ⟨p, -, c1, hc1, e1⟩ := Dist.mem_bind ho
      split_ifs at hc1 with hz
      · obtain ⟨q, hq, c2, hc2, e2⟩ := Dist.mem_bind hc1
        simp only [Dist.pure, List.mem_singleton] at hc2
        subst hc2
        rw [e1, e2] at h ⊢
        exact G.done_chain z _ _ _ _ q hq h
      · simp only [Dist.pure, List.mem_singleton] at hc1
        subst hc1
        rw [e1] at h
        exact absurd h (by simp)
    · simp only [Dist.pure, List.mem_singleton] at ho
      subst ho
      exact absurd h (by simp)
  · simp only [run] at ho
    split_ifs at ho with d pn
    all_goals try
      (simp only [Dist.pure, List.mem_singleton] at ho; subst ho; exact absurd h (by simp))
    all_goals
      split at ho
      · exact G.done_chain z _ _ _ _ o ho h
      · simp only [Dist.pure, List.mem_singleton] at ho
        subst ho; exact absurd h (by simp)

/-- An announced vertex is deeper than the start of the chain, and its pick was already drawn. -/
lemma pick_chain (z : V) (n : ℕ) : ∀ (v : V) (a : Bool) (s : State V), ∀ o ∈ G.chain n v a s,
    o.2.ann = some z → G.depth v ≤ G.depth z ∧ s.pick z ≠ none := by
  induction n with
  | zero =>
    intro v a s o ho h
    simp only [chain, Dist.pure, List.mem_singleton] at ho
    subst ho
    exact absurd h (by simp)
  | succ n ih =>
    intro v a s o ho h
    have qP := G.ann_chain z _ v a s o ho h
    simp only [chain] at ho
    obtain ⟨r, hr, c, hc, e⟩ := Dist.mem_bind ho
    -- a decision does not draw the pick of a regular vertex of `P`
    have keep : r.2.2.pick z = s.pick z := by
      by_cases zv : z = v
      swap
      · unfold step at hr
        split_ifs at hr with h1 h2 h3 h4
        · simp only [Dist.pure, List.mem_singleton] at hr
          rw [hr]
        · obtain ⟨p, hp, c1, hc1, e1⟩ := Dist.mem_bind hr
          obtain ⟨p2, hp2, c2, hc2, e2⟩ := Dist.mem_bind hc1
          simp only [Dist.pure, List.mem_singleton] at hc2
          rw [e1, e2, hc2]
          change p2.2.2.pick z = _
          rw [(G.qCoin_spec v _ p2 hp2).pick]
          exact (G.qPick_spec v s p hp).other z zv
        · obtain ⟨p, hp, c1, hc1, e1⟩ := Dist.mem_bind hr
          simp only [Dist.pure, List.mem_singleton] at hc1
          rw [e1, hc1]
          exact (G.qPick_spec v s p hp).other z zv
        · simp only [Dist.pure, List.mem_singleton] at hr
          rw [hr]
          rfl
        · obtain ⟨p, hp, c1, hc1, e1⟩ := Dist.mem_bind hr
          simp only [Dist.pure, List.mem_singleton] at hc1
          rw [e1, hc1]
          exact (G.qPick_spec v s p hp).other z zv
      subst zv
      unfold step at hr
      rw [if_pos qP.1] at hr
      split_ifs at hr with h2 h4
      · simp only [Dist.pure, List.mem_singleton] at hr
        rw [hr]
      · have pn : s.pick z ≠ none := fun c' => h2 ⟨qP.2, c'⟩
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 pn
        have same : ∀ p ∈ G.qPick z s, p.2.2 = s := by
          intro p hp
          unfold qPick at hp
          rw [hx] at hp
          simp only [Dist.pure, List.mem_singleton] at hp
          rw [hp]
        obtain ⟨p, hp, c1, hc1, e1⟩ := Dist.mem_bind hr
        obtain ⟨p2, hp2, c2, hc2, e2⟩ := Dist.mem_bind hc1
        simp only [Dist.pure, List.mem_singleton] at hc2
        rw [e1, e2, hc2]
        change p2.2.2.pick z = _
        rw [(G.qCoin_spec z _ p2 hp2).pick, same p hp]
      · have pn : s.pick z ≠ none := fun c' => h2 ⟨qP.2, c'⟩
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 pn
        obtain ⟨p, hp, c1, hc1, e1⟩ := Dist.mem_bind hr
        simp only [Dist.pure, List.mem_singleton] at hc1
        rw [e1, hc1]
        change p.2.2.pick z = _
        unfold qPick at hp
        rw [hx] at hp
        simp only [Dist.pure, List.mem_singleton] at hp
        rw [hp]
    split_ifs at hc with told
    · simp only [Dist.pure, List.mem_singleton] at hc
      subst hc
      rw [e, Option.some.injEq] at h
      subst h
      refine ⟨le_rfl, fun c' => ?_⟩
      unfold step at hr
      rw [if_pos qP.1, if_pos ⟨qP.2, c'⟩] at hr
      simp only [Dist.pure, List.mem_singleton] at hr
      rw [hr] at told
      exact absurd told (by simp)
    · split at hc
      · simp only [Dist.pure, List.mem_singleton] at hc
        subst hc
        rw [e] at h
        exact absurd h (by simp)
      · rename_i j hx
        obtain ⟨p, hp, c1, hc1, e1⟩ := Dist.mem_bind hc
        simp only [Dist.pure, List.mem_singleton] at hc1
        subst hc1
        rw [e, e1] at h
        obtain ⟨d, pk⟩ := ih _ _ _ p hp h
        obtain ⟨pj, -, -⟩ := G.nxt_spec hx
        have := G.depth_par j v pj
        exact ⟨by omega, keep ▸ pk⟩

lemma pick_run (z : V) (s : State V) (e : Trial V) : ∀ o ∈ G.run s e,
    o.2.ann = some z → s.pick z ≠ none := by
  intro o ho h
  rcases e with g | v
  · simp only [run] at ho
    split_ifs at ho with c
    · obtain ⟨p, hp, c1, hc1, e1⟩ := Dist.mem_bind ho
      split_ifs at hc1 with hz
      · obtain ⟨q, hq, c2, hc2, e2⟩ := Dist.mem_bind hc1
        simp only [Dist.pure, List.mem_singleton] at hc2
        subst hc2
        rw [e1, e2] at h
        obtain ⟨d, pk⟩ := G.pick_chain z _ _ _ _ q hq h
        have dz := G.depth_par hz.choose g hz.choose_spec.1
        have zg : z ≠ g := fun c' => by rw [c'] at d; omega
        change p.2.2.pick z ≠ none at pk
        rwa [(G.qPick_spec g s p hp).other z zg] at pk
      · simp only [Dist.pure, List.mem_singleton] at hc1
        subst hc1
        rw [e1] at h
        exact absurd h (by simp)
    · simp only [Dist.pure, List.mem_singleton] at ho
      subst ho
      exact absurd h (by simp)
  · simp only [run] at ho
    split_ifs at ho with d pn
    all_goals try
      (simp only [Dist.pure, List.mem_singleton] at ho; subst ho; exact absurd h (by simp))
    all_goals
      split at ho
      · exact (G.pick_chain z _ _ _ _ o ho h).2
      · simp only [Dist.pure, List.mem_singleton] at ho
        subst ho; exact absurd h (by simp)

/-- The trials that remain are in an allowed order, knowing the past `s`. -/
def Ok (l : List (Trial V)) (s : State V) : Prop :=
  ∃ up down : List V, l = up.map .prep ++ down.map .loc ∧
    up.Pairwise (fun a b => G.depth b ≤ G.depth a) ∧
    ∀ u, G.isP u = true → 0 < G.q u → u ∈ up ∨ s.pick u ≠ none

lemma ok_step {e : Trial V} {l : List (Trial V)} {s : State V} (h : G.Ok (e :: l) s) :
    G.Pre s e ∧ ∀ t, Le s t → G.Post s e t → G.Ok l t := by
  obtain ⟨up, down, el, so, pr⟩ := h
  cases up with
  | cons a up =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at el
    obtain ⟨rfl, rfl⟩ := el
    rw [List.pairwise_cons] at so
    refine ⟨fun u du iu qu => ?_, fun t le post => ⟨up, down, rfl, so.2, fun u iu qu => ?_⟩⟩
    · rcases pr u iu qu with m | m
      · rcases List.mem_cons.1 m with rfl | m
        · exact absurd du (lt_irrefl _)
        · exact absurd (so.1 u m) (not_le.2 du)
      · exact m
    · rcases pr u iu qu with m | m
      · rcases List.mem_cons.1 m with rfl | m
        · exact Or.inr (post iu qu)
        · exact Or.inl m
      · exact Or.inr (pick_ne le m)
  | nil =>
    simp only [List.map_nil, List.nil_append] at el pr
    cases down with
    | nil => simp at el
    | cons v down =>
      simp only [List.map_cons, List.cons.injEq] at el
      obtain ⟨rfl, rfl⟩ := el
      have all : ∀ u, G.isP u = true → 0 < G.q u → s.pick u ≠ none := fun u iu qu =>
        (pr u iu qu).resolve_left List.not_mem_nil
      exact ⟨all, fun t le _ => ⟨[], down, rfl, List.Pairwise.nil, fun u iu qu =>
        Or.inr (pick_ne le (all u iu qu))⟩⟩

end SForest

variable {F : SForest V} {qb : ℝ} (K : CertFam F qb) (es : List (Trial V)) (m : ℕ) (Δ : ℝ)

/-- What is known at a position: the state `b` at the beginning of the trial, and whether its outcome has
been revealed. -/
def At (c0 : Finset V) (t : ℕ) (τ : RS V) : Prop :=
  τ.c = c0 ∧ ∃ b, (K.G c0).Inv none b ∧ (K.G c0).Good b ∧ (K.G c0).Ok (es.drop ((t - 1) / (m + 1))) b ∧
    (∀ u ∈ (K.G c0).runAll (es.drop ((t - 1) / (m + 1))) b,
      ∃ u' ∈ (K.G c0).runAll es SForest.init, u'.2.1 = u.2.1) ∧
    ((τ.rev = false ∧ τ.s = b) ∨ (τ.rev = true ∧ (t - 1) % (m + 1) ≠ 0 ∧
      ∀ e, es[(t - 1) / (m + 1)]? = some e → ∃ r ∈ (K.G c0).run b e, r.2.st = τ.s))

lemma next_divmod (t : ℕ) (ht : 1 ≤ t) (m : ℕ) :
    ((t - 1) % (m + 1) = m → t / (m + 1) = (t - 1) / (m + 1) + 1 ∧ t % (m + 1) = 0) ∧
    ((t - 1) % (m + 1) ≠ m → t / (m + 1) = (t - 1) / (m + 1) ∧ t % (m + 1) = (t - 1) % (m + 1) + 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have d := Nat.div_add_mod u (m + 1)
  have l := Nat.mod_lt u (Nat.succ_pos m)
  set q := u / (m + 1)
  set r := u % (m + 1)
  have key : ∀ q' r', r' < m + 1 → u + 1 = r' + (m + 1) * q' → (u + 1) / (m + 1) = q' ∧ (u + 1) % (m + 1) = r' := by
    intro q' r' h e
    rw [e]
    constructor
    · rw [Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt h, zero_add]
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine key (q + 1) 0 (Nat.succ_pos m) ?_
    rw [zero_add, Nat.mul_succ]; omega
  · refine key q (r + 1) (by omega) (by omega)

/-- **The states along a word of positive mass.** -/
theorem trace (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) {up down : List V} (O : F.Orders up down)
    {w : Fin (rlen (trials up down) m) → Letter V} (hw : 0 < rp K (trials up down) m Δ w) :
    ∃ c0 : Finset V, c0 = (cst (ru m) RS.init w 1).c ∧
      (∃ u ∈ (K.G c0).runAll (trials up down) SForest.init,
        u.2.1 = (cst (ru m) RS.init w (rlen (trials up down) m)).s) ∧
      (∀ t t', t ≤ t' → t' ≤ rlen (trials up down) m →
        Le (cst (ru m) RS.init w t).s (cst (ru m) RS.init w t').s) ∧
      ∀ t (ht : t < rlen (trials up down) m) z, annOf (w ⟨t, ht⟩) = some z →
        (0 < (K.G c0).q z ∧ (K.G c0).isP z = true ∧ (cst (ru m) RS.init w t).s.pick z ≠ none ∧
          (cst (ru m) RS.init w t).s.coin z ≠ some true ∧ (cst (ru m) RS.init w (t + 1)).s.coin z = some true) ∧
        (cst (ru m) RS.init w (t + 1)).s.pres z = some true ∧
        ∀ j, F.par j = some z → (cst (ru m) RS.init w (t + 1)).s.pres j ≠ none := by
  generalize hes : trials up down = es at w hw ⊢
  set st : ℕ → RS V := fun t => cst (ru m) RS.init w t with hst
  have step : ∀ t (h : t < rlen es m), st (t + 1) = ru m t (st t) (w ⟨t, h⟩) := fun t h =>
    cst_succ (ru m) RS.init w ⟨t, h⟩
  have pos : ∀ t (h : t < rlen es m), 0 < rk K es m Δ t (st t) (w ⟨t, h⟩) := by
    intro t h
    refine lt_of_le_of_ne (rk_nonneg K es m Δ h0 h1 _ _ _) fun c => hw.ne' ?_
    exact prod_eq_zero (mem_univ (⟨t, h⟩ : Fin (rlen es m))) c.symm
  set c0 := (st 1).c with hc0
  have len1 : 0 < rlen es m := Nat.succ_pos _
  have first : (st 1).s = SForest.init ∧ (st 1).rev = false := by
    have e : st 1 = ru m 0 RS.init (w ⟨0, len1⟩) := step 0 len1
    rw [e]
    unfold ru
    rw [if_pos rfl]
    split <;> exact ⟨rfl, rfl⟩
  have Okinit : (K.G c0).Ok es SForest.init := by
    refine ⟨up, down, hes.symm, ?_, fun u _ _ => Or.inl (O.up_all u)⟩
    rw [K.depth_eq]; exact O.up_sorted
  -- one position
  have move : ∀ t (ht : t < rlen es m), 1 ≤ t → At K es m c0 t (st t) →
      At K es m c0 (t + 1) (st (t + 1)) ∧ Le (st t).s (st (t + 1)).s ∧
      ∀ z, annOf (w ⟨t, ht⟩) = some z →
        (0 < (K.G c0).q z ∧ (K.G c0).isP z = true ∧ (st t).s.pick z ≠ none ∧
          (st t).s.coin z ≠ some true ∧ (st (t + 1)).s.coin z = some true) ∧
        (st (t + 1)).s.pres z = some true ∧
        ∀ j, F.par j = some z → (st (t + 1)).s.pres j ≠ none := by
    intro t ht t1 ⟨cc, b, Ib, Gb, Okb, path, cases⟩
    set i := (t - 1) / (m + 1) with hi
    set s := (t - 1) % (m + 1) with hs
    have t0 : t ≠ 0 := by omega
    have il : i < es.length := by
      have h2 : t - 1 < es.length * (m + 1) := by unfold rlen at ht; omega
      exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).2 h2
    have he : es[i]? = some es[i] := List.getElem?_eq_getElem il
    have dropc : es.drop i = es[i] :: es.drop (i + 1) := List.drop_eq_getElem_cons il
    have sm : s ≤ m := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m))
    obtain ⟨pre, onward⟩ := (K.G c0).ok_step (dropc ▸ Okb)
    have good := (K.G c0).run_good b Ib Gb es[i] pre
    have inv := (K.G c0).run_spec b Ib es[i]
    have nd := next_divmod t t1 m
    have p := pos t ht
    have kform : rk K es m Δ t (st t) (w ⟨t, ht⟩) = (if (st t).rev = true then
        (if w ⟨t, ht⟩ = none then 1 else 0)
        else if s < m then (match w ⟨t, ht⟩ with
          | none => 1 - Δ
          | some (Sum.inl o) => Δ * (K.G c0).pE (st t).s es[i] o
          | some (Sum.inr _) => 0)
        else (match w ⟨t, ht⟩ with
          | some (Sum.inl o) => (K.G c0).pE (st t).s es[i] o
          | _ => 0)) := by
      unfold rk
      rw [if_neg t0, ← hi, he, cc]
      rfl
    rw [kform] at p
    have e1 := step t ht
    have su : st (t + 1) = (if s = m then
        (match w ⟨t, ht⟩ with
          | some (Sum.inl o) => (st t).put o (decide (¬ s < m))
          | _ => st t).fresh
        else match w ⟨t, ht⟩ with
          | some (Sum.inl o) => (st t).put o (decide (¬ s < m))
          | _ => st t) := by
      rw [e1]
      unfold ru
      rw [if_neg t0]
      rfl
    -- an outcome of the trial
    have outcome : ∀ o, (st t).rev = false → (st t).s = b → w ⟨t, ht⟩ = some (Sum.inl o) →
        ∃ r ∈ (K.G c0).run b es[i], r.2.st = o.1 ∧ r.2.ann = o.2 := by
      intro o rv sv ho
      have q : 0 < (K.G c0).pE b es[i] o := by
        rw [rv, ho] at p
        simp only [Bool.false_eq_true, if_false, sv] at p
        split_ifs at p
        · exact pos_of_mul_pos_right p h0
        · exact p
      by_contra no
      push Not at no
      have : (K.G c0).pE b es[i] o = 0 := by
        unfold pE
        refine (Dist.ex_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_).trans (by simp [Dist.ex])
        rw [if_neg fun c => no r hr (by rw [← c]) (by rw [← c])]
      exact q.ne' this
    -- the next position, `τ'` being the state before the reset
    have finish : ∀ τ' : RS V, τ'.c = c0 → (τ'.rev = false ∧ τ'.s = b ∧ s ≠ m) ∨
          (τ'.rev = true ∧ ∃ r ∈ (K.G c0).run b es[i], r.2.st = τ'.s) →
        st (t + 1) = (if s = m then τ'.fresh else τ') → At K es m c0 (t + 1) (st (t + 1)) := by
      intro τ' c' h' eq
      unfold At
      rw [Nat.add_sub_cancel]
      by_cases last : s = m
      · rw [if_pos last] at eq
        obtain ⟨dv, md⟩ := nd.1 (hs ▸ last)
        rcases h' with ⟨-, -, ne⟩ | ⟨-, r, hr, er⟩
        · exact absurd last ne
        refine ⟨by rw [eq]; exact c', r.2.st, (inv r hr).1, (good r hr).1.good, ?_, ?_, Or.inl ⟨by rw [eq]; rfl,
          by rw [eq]; exact er.symm⟩⟩
        · rw [dv, ← hi]
          exact onward _ (good r hr).1.le (good r hr).2
        · rw [dv, ← hi]
          intro u hu
          have mem : (r.1 * (u.1 * 1), (u.2.1, r.2.ann.toList ++ u.2.2)) ∈
              (K.G c0).runAll (es[i] :: es.drop (i + 1)) b := by
            simp only [SForest.runAll, Dist.bind, Dist.pure, List.mem_flatMap, List.mem_map]
            exact ⟨r, hr, (u.1 * 1, (u.2.1, r.2.ann.toList ++ u.2.2)),
              ⟨u, hu, _, List.mem_singleton_self _, rfl⟩, rfl⟩
          rw [← dropc] at mem
          obtain ⟨u', h1, h2⟩ := path _ mem
          exact ⟨u', h1, h2⟩
      · rw [if_neg last] at eq
        obtain ⟨dv, md⟩ := nd.2 (hs ▸ last)
        refine ⟨by rw [eq]; exact c', b, Ib, Gb, by rw [dv, ← hi]; exact Okb, by rw [dv, ← hi]; exact path, ?_⟩
        rcases h' with ⟨rv, sv, -⟩ | ⟨rv, r, hr, er⟩
        · exact Or.inl ⟨by rw [eq]; exact rv, by rw [eq]; exact sv⟩
        · refine Or.inr ⟨by rw [eq]; exact rv, by rw [md]; omega, fun e he' => ?_⟩
          rw [dv, ← hi, he, Option.some.injEq] at he'
          subst he'
          exact ⟨r, hr, by rw [eq]; exact er⟩
    rcases cases with ⟨rv, sv⟩ | ⟨rv, s0, ex⟩
    swap
    · have wn : w ⟨t, ht⟩ = none := by
        by_contra c
        rw [rv, if_pos rfl, if_neg c] at p
        exact lt_irrefl _ p
      simp only [wn] at su
      refine ⟨finish (st t) cc (Or.inr ⟨rv, ex _ he⟩) su, ?_, fun z hz => ?_⟩
      · rw [su]; split_ifs <;> exact Le.refl _
      · rw [wn] at hz; exact absurd hz (by simp [annOf])
    · rcases hwv : w ⟨t, ht⟩ with _ | (o | c)
      · rw [hwv] at su
        have ne : s ≠ m := by
          intro c
          rw [rv, hwv, c] at p
          simp at p
        refine ⟨finish (st t) cc (Or.inl ⟨rv, sv, ne⟩) su, ?_, fun z hz => ?_⟩
        · rw [su, if_neg ne]; exact Le.refl _
        · exact absurd hz (by simp [annOf])
      · rw [hwv] at su
        obtain ⟨r, hr, er, ea⟩ := outcome o rv sv hwv
        have so : (st (t + 1)).s = r.2.st := by rw [su, er]; split_ifs <;> rfl
        refine ⟨finish ((st t).put o (decide (¬ s < m))) cc (Or.inr ⟨rfl, r, hr, er⟩) su, ?_, fun z hz => ?_⟩
        · rw [so, sv]; exact (good r hr).1.le
        · have an : r.2.ann = some z := ea.trans hz
          have D := (good r hr).1
          have coin := ((D.ann z).1 an).2.1
          have pz := (D.good.coinq z (by rw [coin]; simp)).2
          have dn := (K.G c0).done_run z b es[i] r hr an
          have qz := (K.G c0).ann_run z b es[i] r hr an
          have pk := (K.G c0).pick_run z b es[i] r hr an
          have old := ((D.ann z).1 an).2.2
          refine ⟨⟨qz.1, qz.2, by rw [sv]; exact pk, by rw [sv]; exact old, by rw [so]; exact coin⟩,
            by rw [so]; exact pz, fun j hj => ?_⟩
          rw [so]
          exact D.good.kids z dn j (by rw [K.par_eq]; exact hj)
      · exfalso
        rw [rv, hwv] at p
        simp at p
  have all : ∀ t, 1 ≤ t → t ≤ rlen es m → At K es m c0 t (st t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have d0 : (1 - 1) / (m + 1) = 0 := by simp
      refine ⟨rfl, SForest.init, (K.G c0).inv_init, (K.G c0).good_init, ?_, ?_, Or.inl ⟨first.2, first.1⟩⟩
      · rw [d0, List.drop_zero]
        exact Okinit
      · rw [d0, List.drop_zero]
        exact fun u hu => ⟨u, hu, rfl⟩
    | succ t ht ih =>
      intro le
      exact (move t (by omega) ht (ih (by omega))).1
  have one : ∀ t, t < rlen es m → Le (st t).s (st (t + 1)).s := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with z | z
    · subst z
      rw [first.1]
      exact Le.refl _
    · exact (move t ht z (all t z ht.le)).2.1
  have final : ∃ u ∈ (K.G c0).runAll es SForest.init, u.2.1 = (st (rlen es m)).s := by
    obtain ⟨-, b, -, -, -, path, cases⟩ := all (rlen es m) len1 le_rfl
    have d : (rlen es m - 1) / (m + 1) = es.length ∧ (rlen es m - 1) % (m + 1) = 0 := by
      unfold rlen
      rw [Nat.add_sub_cancel]
      exact ⟨Nat.mul_div_cancel _ (Nat.succ_pos m), Nat.mul_mod_left _ _⟩
    rcases cases with ⟨-, sv⟩ | ⟨-, ne, -⟩
    swap
    · exact absurd d.2 ne
    rw [d.1, List.drop_length] at path
    obtain ⟨u', hu', e⟩ := path (1, (b, [])) (by simp [SForest.runAll, Dist.pure])
    exact ⟨u', hu', e.trans sv.symm⟩
  refine ⟨c0, rfl, final, fun t t' htt => ?_, fun t ht z hz => ?_⟩
  · induction t', htt using Nat.le_induction with
    | base => intro _; exact Le.refl _
    | succ t' _ ih =>
      intro le
      exact (ih (by omega)).trans (one t' (by omega))
  · rcases Nat.eq_zero_or_pos t with z0 | z0
    · subst z0
      have p := pos 0 ht
      unfold rk at p
      rw [if_pos rfl] at p
      rcases h : w ⟨0, ht⟩ with _ | (o | c)
      · rw [h] at p; exact absurd p (lt_irrefl 0)
      · rw [h] at p; exact absurd p (lt_irrefl 0)
      · rw [h] at hz; exact absurd hz (by simp [annOf])
    · exact (move t ht z0 (all t z0 ht.le)).2.2 z hz

end Combined.Draw
