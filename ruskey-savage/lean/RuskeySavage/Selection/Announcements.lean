module

public import RuskeySavage.Selection.HistoryBounds

@[expose] public section

/-!
# The reading proposition: the two history bounds

`signal_total_le` is the signal inequality; `announce_total_le` is point (iii) before the subdivision in early
positions, `announce_total_zeta` its form with `q h ≤ 1/36`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw.SForest

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (F : SForest V)

lemma sm_nonneg (z : V) : 0 ≤ F.sm z := by
  unfold sm
  have := F.w_nonneg z
  have := F.w_le z
  split_ifs <;> linarith

/-- The numerical inequality behind the signal inequality: `3 u R + J ≤ 3 v` in the four cases of the article. -/
lemma key_ineq {u z : V} (hz : F.par z = some u) (hzw : F.sigW z) :
    F.R u z * (3 * F.sm u) + F.J u z ≤ 3 * F.sm z := by
  have pz : F.isP z = !F.isP u := F.isP_par z u hz
  have hm := F.w_le_mass hz
  have wz0 := F.w_nonneg z
  have wu0 := F.w_nonneg u
  have wu1 := F.w_le u
  have q0 := F.q_nonneg u
  have qa := F.q_le u
  have smz : F.sm z = if F.isP z = true then F.w z else 1 - F.w z := by
    unfold sm
    rw [if_pos ⟨hzw, by rw [hz]; simp⟩]
  -- the signal mass into `u`
  have smu : F.sigW u → F.sm u = if F.isP u = true then F.w u else 1 - F.w u := by
    intro h
    unfold sm
    by_cases r : F.par u = none
    · rw [if_neg fun c => c.2 r]
      have w0 := (F.root u r).1
      split_ifs with a
      · exact w0.symm
      · exfalso
        unfold sigW at h
        rw [if_neg a, w0] at h
        norm_num at h
    · rw [if_pos ⟨h, r⟩]
  have smu0 : ¬ F.sigW u → F.sm u = 0 := fun h => by
    unfold sm; rw [if_neg fun c => h c.1]
  rcases hb : F.isP u with _ | _
  · -- `u` outside `P`, `z` in `P`
    rw [hb, Bool.not_false] at pz
    have wz : F.w z < 1 / 2 := by
      have := hzw; unfold sigW at this; rwa [pz, if_pos rfl] at this
    rw [smz, pz, if_pos rfl]
    unfold J R
    rw [if_pos pz, hb]
    simp only [Bool.false_eq_true, if_false]
    by_cases low : F.w u ≤ 2 / 3
    · have : F.sm u = 0 := smu0 fun h => by
        unfold sigW at h
        rw [hb, if_neg Bool.false_ne_true] at h
        linarith
      rw [this, if_pos low, mul_zero, mul_zero, zero_add]
    · have s : F.sigW u := by
        unfold sigW; rw [hb, if_neg Bool.false_ne_true]; exact not_le.1 low
      rw [smu s, hb, if_neg Bool.false_ne_true, if_neg low]
      by_cases r : 0 < F.q u
      · rw [if_pos r, if_pos r]
        have m0 := F.mass_reg_pos r
        have a0 := F.w_pos_of_reg r
        have c : F.mass u = 1 + F.q u - F.w u := by have := F.reg' r; linarith
        have key : F.w z / F.mass u * (3 * (1 - F.w u)) + F.q u * F.w z / (F.w u * F.mass u) =
            F.w z * (3 * (1 - F.w u) * F.w u + F.q u) / (F.w u * F.mass u) := by
          field_simp
        rw [key, div_le_iff₀ (mul_pos a0 m0)]
        have third : F.q u ≤ 3 * F.q u * F.w u := by
          nlinarith [mul_nonneg q0 (by linarith : (0 : ℝ) ≤ 3 * F.w u - 1)]
        have inner : 3 * (1 - F.w u) * F.w u + F.q u ≤ 3 * (F.w u * F.mass u) := by
          rw [c]; nlinarith
        have := mul_le_mul_of_nonneg_left inner wz0
        linarith
      · rw [if_neg r, if_neg r, add_zero]
        rcases eq_or_lt_of_le wu1 with e | e
        · rw [e, sub_self, mul_zero, mul_zero]; linarith
        · have : (1 : ℝ) - F.w u ≠ 0 := by linarith
          rw [mul_comm (3 : ℝ), ← mul_assoc, div_mul_cancel₀ _ this, mul_comm]
  · -- `u` in `P`, `z` outside `P`
    rw [hb, Bool.not_true] at pz
    have wz : 2 / 3 < F.w z := by
      have := hzw; unfold sigW at this; rwa [pz, if_neg Bool.false_ne_true] at this
    have tot : F.w u + F.w z ≤ 1 + F.q u := by
      by_cases r : 0 < F.q u
      · have := F.reg' r; linarith
      · have := F.ord' r; linarith
    have qs := F.q_small u hb
    have wu : F.w u < 1 / 2 := by linarith
    have su : F.sigW u := by unfold sigW; rw [hb, if_pos rfl]; exact wu
    rw [smz, pz, smu su, hb, if_pos rfl]
    simp only [Bool.false_eq_true, if_false]
    unfold J R
    rw [if_pos hb, if_neg (show ¬ F.isP z = true by simp [pz])]
    by_cases r : 0 < F.q u
    · rw [if_pos r, if_pos r]
      have a0 := F.w_pos_of_reg r
      have m0 := F.mass_reg_pos r
      have c : F.mass u = 1 + F.q u - F.w u := by have := F.reg' r; linarith
      have e : (1 - F.q u / F.w u) * (3 * F.w u) = 3 * (F.w u - F.q u) := by
        field_simp
      have launch : (F.mass u - F.w z) / F.mass u ≤ 2 * (F.mass u - F.w z) := by
        rw [div_le_iff₀ m0]
        have : 1 ≤ 2 * F.mass u := by linarith
        nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hm)]
      rw [e]
      linarith
    · rw [if_neg r, if_neg r, one_mul]
      have q00 : F.q u = 0 := le_antisymm (not_lt.1 r) q0
      have w1 : 0 < 1 - F.w u := by linarith
      have launch : (1 - F.w z - F.w u) / (1 - F.w u) ≤ 2 * (1 - F.w z - F.w u) := by
        rw [div_le_iff₀ w1]
        have n0 : 0 ≤ 1 - F.w z - F.w u := by linarith
        have : 1 ≤ 2 * (1 - F.w u) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left this n0]
      linarith

/-- A vertex whose parent edge cannot send a signal never receives one. -/
lemma total_sig_zero {z : V} (h : ¬ (F.sigW z ∧ F.par z ≠ none)) {s t : State V}
    {l : List (Trial V × State V)} : total (fun s e => F.pSig s e z) l = 0 := by
  unfold total
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  unfold pSig
  refine (Dist.ex_congr (g := fun _ => (0 : ℝ)) fun o ho => ?_).trans (by simp [Dist.ex])
  unfold hit
  rw [if_neg fun c => h (F.run_sent p.2 p.1 o ho z c)]

/-- **The signal inequality**: along every history, the probabilities that the trials send a signal to `z` add up to at
most three times the marginal probability of the signalled state. -/
theorem signal_total_le (z : V) {t : State V} {l : List (Trial V × State V)} (H : F.Hist init l t) :
    total (fun s e => F.pSig s e z) l ≤ 3 * F.sm z := by
  induction h : F.depth z using Nat.strong_induction_on generalizing z with
  | _ d ih =>
    by_cases c : F.sigW z ∧ F.par z ≠ none
    swap
    · rw [F.total_sig_zero c (s := init) (t := t)]
      have := F.sm_nonneg z; linarith
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 c.2
    have du := F.depth_par z u hu
    have above := ih (F.depth u) (by omega) u rfl
    have step := F.total_le_of_step (fun s e => F.pSig s e z) (fun s e => F.pSig s e u) (F.pot u z)
      (F.R u z) (fun s e J0 => F.run_potential hu c.1 s e J0) H F.inv_init
    have start : F.pot u z init ≤ F.J u z := by
      unfold pot
      split_ifs
      exacts [le_rfl, F.J_nonneg hu]
    have last := F.pot_nonneg hu t
    have := mul_le_mul_of_nonneg_left above (F.R_nonneg u z)
    have := F.key_ineq hu c.1
    linarith

/-! ## Announcements -/

/-- Indicator of "the double of `h` is announced". -/
def told (h : V) (o : Out V) : ℝ := if o.ann = some h then 1 else 0

/-- A chain announces `h` only by reaching it: probability at most `q h / w h` once it is reached. -/
lemma chain_ann {h : V} (hq : 0 < F.q h) (hP : F.isP h = true) (n : ℕ) :
    ∀ (v : V) (s : State V), F.fuel ≤ n + F.depth v → F.Ready v s →
      (∀ a, v = h → Dist.ex (F.chain n v a s) (told h) ≤ if a then F.q h / F.w h else 0) ∧
      (∀ a, v ≠ h →
        Dist.ex (F.chain n v a s) (told h) ≤ F.q h / F.w h * Dist.ex (F.chain n v a s) (hit h)) := by
  have ratio : 0 ≤ F.q h / F.w h := div_nonneg (F.q_nonneg h) (F.w_nonneg h)
  induction n with
  | zero =>
    intro v s hn
    have := F.depth_lt_fuel v
    omega
  | succ n ih =>
    intro v s hn r
    -- expectation of a chain in terms of its first decision
    have split : ∀ (a : Bool) (f : Out V → ℝ), Dist.ex (F.chain (n + 1) v a s) f =
        Dist.ex (F.step v a s) (fun b => if b.1 then f ⟨b.2, [], some v⟩ else
          match F.nxt v b.2 with
          | none => f ⟨b.2, [], none⟩
          | some j => Dist.ex (F.chain n j (F.isP j) b.2) (fun o => f ⟨o.st, j :: o.sent, o.ann⟩)) := by
      intro a f
      change Dist.ex (Dist.bind (F.step v a s) _) _ = _
      rw [Dist.ex_bind]
      refine Dist.ex_congr fun b _ => ?_
      split_ifs
      · rw [Dist.ex_pure]
      · cases hx : F.nxt v b.2.2 with
        | none => simp only [Dist.ex_pure]
        | some j =>
          dsimp only
          rw [Dist.ex_bind]
          exact Dist.ex_congr fun o _ => by rw [Dist.ex_pure]
    have inner : ∀ a, ∀ b ∈ F.step v a s, ∀ j, F.nxt v b.2.2 = some j →
        F.par j = some v ∧ F.fuel ≤ n + F.depth j ∧ F.Ready j b.2.2 := by
      intro a b hb j hj
      have S := F.step_spec v a s b hb
      have p := (F.nxt_spec hj).1
      have := F.depth_par j v p
      exact ⟨p, by omega, F.ready_next S r hj⟩
    constructor
    · intro a e
      subst e
      -- the only way to announce `v` is at its own decision
      have first : Dist.ex (F.chain (n + 1) v a s) (told v) ≤
          Dist.ex (F.step v a s) (fun b => if b.1 then 1 else 0) := by
        rw [split]
        refine Dist.ex_mono (F.nn_step _ _ _) fun b hb => ?_
        split_ifs with k
        · unfold told; simp
        cases hx : F.nxt v b.2.2 with
        | none => simp [told]
        | some j =>
          obtain ⟨p, f, rj⟩ := inner a b hb j hx
          have dj := F.depth_par j v p
          have jv : j ≠ v := fun c => by rw [c] at dj; omega
          dsimp only
          have none_hit : Dist.ex (F.chain n j (F.isP j) b.2.2) (hit v) = 0 := by
            refine (Dist.ex_congr (g := fun _ => (0 : ℝ)) fun o ho => ?_).trans (by simp [Dist.ex])
            unfold hit
            rw [if_neg]
            intro c
            have := (F.chain_spec n j _ _ f rj o ho).2.2 v c
            omega
          have := (ih j b.2.2 f rj).2 (F.isP j) jv
          rw [none_hit, mul_zero] at this
          exact this
      refine first.trans ?_
      unfold step
      rw [if_pos hq]
      split_ifs with hg ha ha
      · rw [Dist.ex_pure]; simpa using ratio
      · rw [Dist.ex_pure]; simp
      · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 fun c => hg ⟨hP, c⟩
        have : F.qPick v s = Dist.pure (x, s) := by unfold qPick; rw [hx]
        rw [this, Dist.ex_bind, Dist.ex_pure, Dist.ex_bind,
          F.ex_qCoin_fresh (s := s) (r.inv.coin v r.fresh), Fintype.sum_bool]
        simp only [Dist.ex_pure, hP, Bool.true_and, if_true, Bool.false_eq_true, if_false, mul_one,
          mul_zero, add_zero]
        simp [muCoin]
      · rw [Dist.ex_bind]
        have z : ∀ p ∈ F.qPick v s, Dist.ex (Dist.pure (false, F.mark p.2.2 v fun j => decide (p.2.1 = some j)))
            (fun b => if b.1 then (1 : ℝ) else 0) = 0 := fun p _ => by simp
        rw [Dist.ex_congr (g := fun _ => (0 : ℝ)) z]
        simp [Dist.ex]
    · intro a vh
      rw [split, split, ← Dist.ex_const_mul]
      refine Dist.ex_mono (F.nn_step _ _ _) fun b hb => ?_
      split_ifs with k
      · simp [told, hit, vh]
      cases hx : F.nxt v b.2.2 with
      | none => simp [told, hit]
      | some j =>
        obtain ⟨p, f, rj⟩ := inner a b hb j hx
        dsimp only
        change Dist.ex (F.chain n j (F.isP j) b.2.2) (told h) ≤ _
        rcases eq_or_ne j h with jh | jh
        · have one : Dist.ex (F.chain n j (F.isP j) b.2.2) (fun o => hit h ⟨o.st, j :: o.sent, o.ann⟩) = 1 := by
            rw [Dist.ex_congr (g := fun _ => (1 : ℝ)) fun o _ => by
              unfold hit; rw [if_pos (by rw [jh]; exact List.mem_cons_self)]]
            exact F.ex_chain_one _ _ _ _
          rw [one, mul_one]
          have := (ih j b.2.2 f rj).1 (F.isP j) jh
          rw [jh, hP] at this ⊢
          simpa using this
        · have same : Dist.ex (F.chain n j (F.isP j) b.2.2) (fun o => hit h ⟨o.st, j :: o.sent, o.ann⟩) =
              Dist.ex (F.chain n j (F.isP j) b.2.2) (hit h) :=
            Dist.ex_congr fun o _ => by simp [hit, List.mem_cons, jh.symm]
          rw [same]
          exact (ih j b.2.2 f rj).2 (F.isP j) jh

/-- The own announcement of `h`: by its local decision, when its parent edge is heavy. -/
noncomputable def potA (h : V) (s : State V) : ℝ :=
  if s.done h = false then (if F.w h < 1 / 2 then 0 else F.q h / F.w h) else 0

lemma run_announce {h : V} (hq : 0 < F.q h) (hP : F.isP h = true) (s : State V) (e : Trial V)
    (J0 : F.Inv none s) : ∀ o ∈ F.run s e,
      F.pAnn s e h + F.potA h o.2.st ≤ F.q h / F.w h * F.pSig s e h + F.potA h s := by
  intro o ho
  have E := (F.run_spec s J0 e o ho).2
  have ratio : 0 ≤ F.q h / F.w h := div_nonneg (F.q_nonneg h) (F.w_nonneg h)
  have pot0 : ∀ t : State V, 0 ≤ F.potA h t := fun t => by
    unfold potA; split_ifs <;> linarith
  have mono : F.potA h o.2.st ≤ F.potA h s := by
    unfold potA
    by_cases a : o.2.st.done h = false
    · have b : s.done h = false := by
        by_contra c
        rw [E.done h (by simpa using c)] at a
        exact Bool.noConfusion a
      rw [if_pos a, if_pos b]
    · rw [if_neg a]
      split_ifs <;> linarith
  have nnS : 0 ≤ F.pSig s e h :=
    Dist.ex_nonneg (F.nn_run s e) fun _ _ => by unfold hit; split_ifs <;> norm_num
  have nothing : F.pAnn s e h = 0 →
      F.pAnn s e h + F.potA h o.2.st ≤ F.q h / F.w h * F.pSig s e h + F.potA h s := by
    intro z
    rw [z, zero_add]
    exact le_trans mono (le_add_of_nonneg_left (mul_nonneg ratio nnS))
  have fromAbove : F.pAnn s e h ≤ F.q h / F.w h * F.pSig s e h →
      F.pAnn s e h + F.potA h o.2.st ≤ F.q h / F.w h * F.pSig s e h + F.potA h s :=
    fun k => add_le_add k mono
  have silent : ∀ t : State V, Dist.ex (Dist.pure (⟨t, [], none⟩ : Out V))
      (fun o => if o.ann = some h then (1 : ℝ) else 0) = 0 := fun t => by simp
  rcases e with g | v
  · by_cases c : 0 < F.q g ∧ F.isP g = true ∧ s.pick g = none
    swap
    · refine nothing ?_
      unfold pAnn
      simp only [run, if_neg c, silent]
    refine fromAbove ?_
    unfold pAnn pSig
    rw [F.ex_prep J0 c, F.ex_prep J0 c, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (F.muPick_nonneg g x)
    by_cases ex : ∃ z, F.par z = some g ∧ 2 / 3 < F.w z ∧ x ≠ some z ∧ s.done z = false
    swap
    · rw [dif_neg ex, dif_neg ex]
      simp [hit]
    rw [dif_pos ex, dif_pos ex]
    obtain ⟨h1, h2, h3, h4⟩ := ex.choose_spec
    have rd := F.ready_prep' J0 c h1 h2 h3 h4
    have P0 : F.isP ex.choose = false := by rw [F.isP_par _ g h1, c.2.1]; rfl
    have zh : ex.choose ≠ h := fun k => by rw [k, hP] at P0; exact Bool.noConfusion P0
    have lz : ∀ t : State V, Dist.ex (F.chain F.fuel ex.choose false t)
          (fun o => hit h ⟨o.st, ex.choose :: o.sent, o.ann⟩) =
        Dist.ex (F.chain F.fuel ex.choose false t) (hit h) := fun t =>
      Dist.ex_congr fun q _ => by simp [hit, List.mem_cons, zh.symm]
    rw [lz]
    exact (F.chain_ann hq hP F.fuel ex.choose _ (by omega) rd).2 false zh
  · by_cases d : s.done v = false
    swap
    · refine nothing ?_
      unfold pAnn
      simp only [run, if_neg d, silent]
    cases ha : (if F.par v = none then some false else s.pres v) with
    | none =>
      refine nothing ?_
      unfold pAnn
      simp only [run, if_pos d, ha, silent]
    | some a =>
      have er : F.run s (.loc v) = F.chain F.fuel v a s := by simp only [run, if_pos d, ha]
      have rd := F.ready_of_inv J0 d
      rcases eq_or_ne v h with k | k
      swap
      · refine fromAbove ?_
        unfold pAnn pSig
        rw [er]
        exact (F.chain_ann hq hP F.fuel v s (by omega) rd).2 a k
      subst k
      have le : F.pAnn s (.loc v) v ≤ if a then F.q v / F.w v else 0 := by
        unfold pAnn
        rw [er]
        exact (F.chain_ann hq hP F.fuel v s (by omega) rd).1 a rfl
      cases a
      · exact nothing (le_antisymm le
          (Dist.ex_nonneg (F.nn_run _ _) fun _ _ => by split_ifs <;> norm_num))
      have np : F.par v ≠ none := fun c => by
        rw [if_pos c, Option.some.injEq] at ha
        exact Bool.noConfusion ha
      have heavy : ¬ F.w v < 1 / 2 := by
        intro c
        have : F.Sig s v := by
          rw [if_neg np] at ha
          exact ⟨hP ▸ ha, by rw [if_pos hP]; exact c⟩
        rw [J0.sig v this (by simp)] at d
        exact Bool.noConfusion d
      have gone : F.potA v o.2.st = 0 := by
        have ho' := ho
        rw [er] at ho'
        unfold potA
        rw [F.chain_done F.fuel v true s (by omega) rd o ho']
        simp
      have full : F.potA v s = F.q v / F.w v := by
        unfold potA
        rw [if_pos d, if_neg heavy]
      rw [gone, full, add_zero]
      exact le_trans le (le_add_of_nonneg_left (mul_nonneg ratio nnS))

/-- **The reading proposition, point (iii)** (before subdivision): along every history of trials, in any order, the
conditional probabilities that a trial announces the double of the regular vertex `h` of `P` add up to at
most `3 q h`, whatever the depth of the trees. -/
theorem announce_total_le {h : V} (hq : 0 < F.q h) (hP : F.isP h = true) {t : State V}
    {l : List (Trial V × State V)} (H : F.Hist init l t) :
    total (fun s e => F.pAnn s e h) l ≤ 3 * F.q h := by
  have a0 := F.w_pos_of_reg hq
  have ratio : 0 ≤ F.q h / F.w h := div_nonneg (F.q_nonneg h) (F.w_nonneg h)
  have step := F.total_le_of_step (fun s e => F.pAnn s e h) (fun s e => F.pSig s e h) (F.potA h)
    (F.q h / F.w h) (fun s e J0 => F.run_announce hq hP s e J0) H F.inv_init
  have last : 0 ≤ F.potA h t := by unfold potA; split_ifs <;> linarith
  have sig := F.signal_total_le h H
  have start : F.potA h init = if F.w h < 1 / 2 then 0 else F.q h / F.w h := if_pos rfl
  have np : F.par h ≠ none := fun c => by
    have := (F.root h c).2; linarith
  have smh : F.sm h = if F.w h < 1 / 2 then F.w h else 0 := by
    unfold sm sigW
    simp only [hP, if_true]
    by_cases c : F.w h < 1 / 2
    · rw [if_pos ⟨c, np⟩, if_pos c]
    · rw [if_neg fun k => c k.1, if_neg c]
  have mul := mul_le_mul_of_nonneg_left sig ratio
  rw [start] at step
  rw [smh] at mul
  split_ifs at step mul with c
  · have : F.q h / F.w h * (3 * F.w h) = 3 * F.q h := by field_simp
    linarith
  · have two : F.q h / F.w h ≤ 2 * F.q h := by
      rw [div_le_iff₀ a0]
      nlinarith [F.q_nonneg h]
    have := F.q_nonneg h
    rw [mul_zero, mul_zero] at mul
    linarith

/-- The form used by the selection: the total is at most `3 ζ²` when `q h ≤ ζ²`. -/
theorem announce_total_zeta {h : V} {ζ : ℝ} (hq : 0 < F.q h) (hP : F.isP h = true) (hz : F.q h ≤ ζ ^ 2)
    {t : State V} {l : List (Trial V × State V)} (H : F.Hist init l t) :
    total (fun s e => F.pAnn s e h) l ≤ 3 * ζ ^ 2 :=
  (F.announce_total_le hq hP H).trans (by linarith)

end Combined.Draw.SForest
