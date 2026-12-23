module

public import RuskeySavage.Selection.Signals

@[expose] public section

/-!
# The history bounds of the reading proposition

Along every history of trials, starting from the empty state, in any order and with any repetitions:

* `SForest.signal_total_le`: the sum of the conditional probabilities that a trial sends a
  signal to `z` is at most `3 v`, `v` being the marginal probability of the signalled state;
* `SForest.announce_total_le` (point (iii) before subdivision): for a regular vertex `h` of `P`, the sum of
  the conditional probabilities that a trial announces `h` is at most `3 q h`.

The proof is a pathwise potential: each vertex can launch a signal by itself only once (`J`), and what comes
from above is damped by `R`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw.SForest

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (F : SForest V)

/-! ## Histories -/

/-- A history: each trial is listed with the past at which it is made, and the next past is one of its
outcomes. -/
inductive Hist : State V → List (Trial V × State V) → State V → Prop
  | nil (s : State V) : Hist s [] s
  | cons {s t : State V} {e : Trial V} {l : List (Trial V × State V)} (o : ℝ × Out V)
      (ho : o ∈ F.run s e) (h : Hist o.2.st l t) : Hist s ((e, s) :: l) t

/-- The sum along a history. -/
def total (f : State V → Trial V → ℝ) (l : List (Trial V × State V)) : ℝ :=
  (l.map fun p => f p.2 p.1).sum

/-- A per-trial inequality with a potential adds up along every history. -/
lemma total_le_of_step (f g : State V → Trial V → ℝ) (Φ : State V → ℝ) (c : ℝ)
    (h : ∀ s e, F.Inv none s → ∀ o ∈ F.run s e, f s e + Φ o.2.st ≤ c * g s e + Φ s)
    {s t : State V} {l : List (Trial V × State V)} (H : F.Hist s l t) (J : F.Inv none s) :
    total f l + Φ t ≤ c * total g l + Φ s := by
  induction H with
  | nil s => simp [total]
  | @cons s t e l o ho H ih =>
    have a := h s e J o ho
    have b := ih (F.run_spec s J e o ho).1
    simp only [total, List.map_cons, List.sum_cons] at b ⊢
    linarith

/-! ## Weights of the signals -/

/-- The weight condition for the edge to `z` to be able to send a signal. -/
def sigW (z : V) : Prop := if F.isP z = true then F.w z < 1 / 2 else 2 / 3 < F.w z

/-- Marginal probability of the signalled state of the edge to `z`. -/
noncomputable def sm (z : V) : ℝ :=
  open Classical in
  if F.sigW z ∧ F.par z ≠ none then (if F.isP z = true then F.w z else 1 - F.w z) else 0

/-- Bound on the probability that `u = par z` launches a signal to `z` by itself. -/
noncomputable def J (u z : V) : ℝ :=
  if F.isP z = true then
    (if F.w u ≤ 2 / 3 then 3 * F.w z
      else if 0 < F.q u then F.q u * F.w z / (F.w u * F.mass u) else 0)
  else (if 0 < F.q u then (F.mass u - F.w z) / F.mass u else (1 - F.w z - F.w u) / (1 - F.w u))

lemma J_nonneg {u z : V} (hz : F.par z = some u) : 0 ≤ F.J u z := by
  have hm := F.w_le_mass hz
  have m0 : 0 ≤ F.mass u := le_trans (F.w_nonneg z) hm
  have wu : 0 ≤ 1 - F.w u := by have := F.w_le u; linarith
  unfold J
  split_ifs with a b c c
  · have := F.w_nonneg z; linarith
  · exact div_nonneg (mul_nonneg (F.q_nonneg u) (F.w_nonneg z)) (mul_nonneg (F.w_nonneg u) m0)
  · exact le_rfl
  · exact div_nonneg (by linarith) m0
  · have := F.ord' c
    exact div_nonneg (by linarith) wu

/-- `u` can still launch a signal by itself. -/
def pending (u : V) (s : State V) : Prop :=
  if 0 < F.q u ∧ F.isP u = true then s.pick u = none else s.done u = false

open Classical in
/-- The potential of the edge to `z`. -/
noncomputable def pot (u z : V) (s : State V) : ℝ := if F.pending u s then F.J u z else 0

lemma pot_nonneg {u z : V} (hz : F.par z = some u) (s : State V) : 0 ≤ F.pot u z s := by
  unfold pot
  split_ifs
  exacts [F.J_nonneg hz, le_rfl]

lemma pot_mono {u z : V} (hz : F.par z = some u) {s s' : State V} (h : Ext s s') :
    F.pot u z s' ≤ F.pot u z s := by
  unfold pot
  split_ifs with a b
  · exact le_rfl
  · refine absurd ?_ b
    unfold pending at a ⊢
    split_ifs at a ⊢
    · exact h.pick u a
    · by_contra c
      rw [h.done u (by simpa using c)] at a
      exact Bool.noConfusion a
  · exact F.J_nonneg hz
  · exact le_rfl

/-! ## What a chain sends -/

/-- Every vertex that receives a signal has a parent and an edge able to send one. -/
lemma chain_sent (n : ℕ) : ∀ (v : V) (a : Bool) (s : State V),
    ∀ o ∈ F.chain n v a s, ∀ y ∈ o.2.sent, F.sigW y ∧ F.par y ≠ none := by
  induction n with
  | zero =>
    intro v a s o ho y hy
    change o ∈ Dist.pure _ at ho
    simp only [Dist.pure, List.mem_singleton] at ho
    rw [ho] at hy
    exact absurd hy List.not_mem_nil
  | succ n ih =>
    intro v a s o ho y hy
    change o ∈ Dist.bind (F.step v a s) _ at ho
    obtain ⟨b, -, c, hc, e⟩ := Dist.mem_bind ho
    rw [e] at hy
    split_ifs at hc
    · simp only [Dist.pure, List.mem_singleton] at hc
      rw [hc] at hy
      exact absurd hy List.not_mem_nil
    · split at hc
      · simp only [Dist.pure, List.mem_singleton] at hc
        rw [hc] at hy
        exact absurd hy List.not_mem_nil
      · rename_i j hx
        obtain ⟨p, hp, c1, hc1, e1⟩ := Dist.mem_bind hc
        simp only [Dist.pure, List.mem_singleton] at hc1
        rw [e1, hc1] at hy
        rcases List.mem_cons.1 hy with h | h
        · obtain ⟨h1, h2, -⟩ := F.nxt_spec hx
          rw [h]
          exact ⟨h2.2, by rw [h1]; simp⟩
        · exact ih _ _ _ p hp y h

lemma run_sent (s : State V) (e : Trial V) :
    ∀ o ∈ F.run s e, ∀ y ∈ o.2.sent, F.sigW y ∧ F.par y ≠ none := by
  intro o ho y hy
  have nil : ∀ t : State V, ∀ x : Option V, o ∈ Dist.pure (⟨t, [], x⟩ : Out V) → False := by
    intro t x h
    simp only [Dist.pure, List.mem_singleton] at h
    rw [h] at hy
    exact absurd hy List.not_mem_nil
  rcases e with h | v
  · simp only [run] at ho
    split_ifs at ho with c
    · obtain ⟨p, -, c1, hc1, e1⟩ := Dist.mem_bind ho
      rw [e1] at hy
      split_ifs at hc1 with hz
      · obtain ⟨q, hq, c2, hc2, e2⟩ := Dist.mem_bind hc1
        simp only [Dist.pure, List.mem_singleton] at hc2
        rw [e2, hc2] at hy
        rcases List.mem_cons.1 hy with k | k
        · obtain ⟨h1, h2, -⟩ := hz.choose_spec
          rw [k]
          refine ⟨?_, by rw [h1]; simp⟩
          have : F.isP hz.choose = false := by rw [F.isP_par _ h h1, c.2.1]; rfl
          unfold sigW
          rw [this, if_neg Bool.false_ne_true]
          exact h2
        · exact F.chain_sent _ _ _ _ q hq y k
      · simp only [Dist.pure, List.mem_singleton] at hc1
        rw [hc1] at hy
        exact absurd hy List.not_mem_nil
    · exact (nil _ _ ho).elim
  · simp only [run] at ho
    split_ifs at ho
    all_goals try exact (nil _ _ ho).elim
    all_goals
      split at ho
      · exact F.chain_sent _ _ _ _ o ho y hy
      · exact (nil _ _ ho).elim

lemma chain_done (n : ℕ) (v : V) (a : Bool) (s : State V) (hn : F.fuel ≤ n + F.depth v)
    (r : F.Ready v s) : ∀ o ∈ F.chain n v a s, o.2.st.done v = true := by
  obtain _ | n := n
  · have := F.depth_lt_fuel v; omega
  intro o ho
  change o ∈ Dist.bind (F.step v a s) _ at ho
  obtain ⟨b, hb, c, hc, e⟩ := Dist.mem_bind ho
  have S := F.step_spec v a s b hb
  have vdone : b.2.2.done v = true := by rw [S.done]; simp
  rw [e]
  split_ifs at hc
  · simp only [Dist.pure, List.mem_singleton] at hc
    rw [hc]; exact vdone
  · split at hc
    · simp only [Dist.pure, List.mem_singleton] at hc
      rw [hc]; exact vdone
    · rename_i j hx
      obtain ⟨p, hp, c1, hc1, e1⟩ := Dist.mem_bind hc
      simp only [Dist.pure, List.mem_singleton] at hc1
      rw [e1, hc1]
      have pj := (F.nxt_spec hx).1
      have := F.depth_par j v pj
      exact (F.chain_spec n j _ _ (by omega) (F.ready_next S r hx) p hp).2.1.done v vdone

/-! ## The potential inequality -/

/-- Probability that a chain from `v` sends a signal to a child of `v`: only its first decision counts. -/
lemma chain_first {v z : V} (hz : F.par z = some v) (n : ℕ) (a : Bool) (s : State V)
    (hn : F.fuel ≤ n + 1 + F.depth v) (r : F.Ready v s) :
    Dist.ex (F.chain (n + 1) v a s) (hit z) ≤ Dist.ex (F.step v a s) (F.nb v z) := by
  change Dist.ex (Dist.bind (F.step v a s) _) _ ≤ _
  rw [Dist.ex_bind]
  refine Dist.ex_mono (F.nn_step _ _ _) fun b hb => ?_
  split_ifs with h
  · rw [Dist.ex_pure]
    exact le_of_eq_of_le (by simp [hit]) (F.nb_nonneg _ _ _)
  cases hx : F.nxt v b.2.2 with
  | none =>
    dsimp only
    rw [Dist.ex_pure]
    exact le_of_eq_of_le (by simp [hit]) (F.nb_nonneg _ _ _)
  | some j =>
    dsimp only
    rw [Dist.ex_bind]
    have S := F.step_spec v a s b hb
    have p := (F.nxt_spec hx).1
    have dj := F.depth_par j v p
    have rj := F.ready_next S r hx
    have deeper : ∀ o ∈ F.chain n j (F.isP j) b.2.2, z ∉ o.2.sent := by
      intro o ho c
      have := (F.chain_spec n j _ _ (by omega) rj o ho).2.2 z c
      have h2 := F.depth_par z v hz
      omega
    by_cases zj : z = j
    · have one : F.nb v z b.2 = 1 := by
        unfold nb
        rw [if_pos]
        exact ⟨by simpa using h, zj ▸ hx⟩
      rw [one]
      refine le_trans (Dist.ex_mono (F.nn_chain _ _ _ _) (g := fun _ => (1 : ℝ)) fun o _ => ?_)
        (le_of_eq (F.ex_chain_one _ _ _ _))
      rw [Dist.ex_pure]
      unfold hit
      split_ifs <;> norm_num
    · refine le_trans (le_of_eq ?_) (F.nb_nonneg _ _ _)
      refine (Dist.ex_congr (g := fun _ => (0 : ℝ)) fun o ho => ?_).trans (by simp [Dist.ex])
      rw [Dist.ex_pure]
      unfold hit
      rw [if_neg]
      rw [List.mem_cons, not_or]
      exact ⟨zj, deeper o ho⟩

/-- The own launch of `u`, knowing the past: it is at most `J u z`, and nothing if `u` cannot launch any
more. -/
lemma step_launch {u z : V} {s : State V} {a : Bool} (hz : F.par z = some u) (hzw : F.sigW z)
    (J0 : F.Inv none s) (hu : s.done u = false)
    (ha : (if F.par u = none then some false else s.pres u) = some a) :
    Dist.ex (F.step u a s) (F.nb u z) ≤ if 0 < F.q u ∧ F.isP u = true then 0 else F.pot u z s := by
  have pz : F.isP z = !F.isP u := F.isP_par z u hz
  have zu : z ≠ u := fun e => by rw [e] at hz; have := F.depth_par u u hz; omega
  have coinu : s.coin u = none := J0.coin u hu
  have hm := F.w_le_mass hz
  have m0 : 0 ≤ F.mass u := le_trans (F.w_nonneg z) hm
  -- the edge above `u` is not in the signalled state, otherwise `u` would be decided
  have unsig : F.par u ≠ none → a = F.isP u → ¬ F.sigW u := by
    intro h1 h2 h3
    rw [if_neg h1] at ha
    have : F.Sig s u := ⟨h2 ▸ ha, h3⟩
    rw [J0.sig u this (by simp)] at hu
    exact Bool.noConfusion hu
  have root : F.par u = none → a = false ∧ F.w u = 0 ∧ ¬ 0 < F.q u := by
    intro h
    rw [if_pos h, Option.some.injEq] at ha
    have := F.root u h
    exact ⟨ha.symm, this.1, by rw [this.2]; exact lt_irrefl 0⟩
  -- the value of `nb` after a marking
  have zero : ∀ (f : V → Bool) (t : State V), f z ≠ F.isP z → F.nb u z (false, F.mark t u f) = 0 := by
    intro f t c
    refine F.nb_zero ?_
    rw [mark_pres, if_pos hz]
    exact fun e => c (Option.some.inj e)
  rcases hb : F.isP u with _ | _
  · -- `u` outside `P`, `z` in `P` with a light edge
    rw [if_neg fun c => Bool.false_ne_true c.2]
    rw [hb, Bool.not_false] at pz
    have pend : F.pending u s := by
      unfold pending
      rw [if_neg (by simp [hb])]
      exact hu
    have pick : s.pick u = none := J0.pick u hu (by simp [hb])
    have Pe : F.pot u z s = F.J u z := if_pos pend
    have mP : F.muPick u (some z) = F.w z / (if 0 < F.q u then F.mass u else 1 - F.w u) := by
      simp [muPick, hz]
    have wz : F.w z < 1 / 2 := by
      have := hzw
      unfold sigW at this
      rwa [pz, if_pos rfl] at this
    have low : a = false → F.w u ≤ 2 / 3 := by
      intro e
      by_cases h : F.par u = none
      · rw [(root h).2.1]; norm_num
      have := unsig h (by rw [hb, e])
      unfold sigW at this
      rw [hb, if_neg Bool.false_ne_true] at this
      linarith
    rw [Pe]
    unfold J
    rw [if_pos pz]
    -- the taken child is absent from the outcomes unless `pick u = z`
    have nopick : ∀ (t : State V) (x : Option V) (g : V → Bool),
        x ≠ some z → (∀ j, g j = true → x = some j) → F.nb u z (false, F.mark t u g) ≤ 0 := by
      intro t x g c hg
      refine (zero g t ?_).le
      rw [pz]
      exact fun e => c (hg z e)
    cases a
    · have small : F.muPick u (some z) ≤ 3 * F.w z := by
        rw [mP]
        have w23 := low rfl
        have den : 1 / 3 ≤ (if 0 < F.q u then F.mass u else 1 - F.w u) := by
          split_ifs with r
          · have := F.reg' r
            linarith
          · linarith
        rw [div_le_iff₀ (by linarith)]
        nlinarith [F.w_nonneg z]
      rw [if_pos (low rfl)]
      refine le_trans ?_ small
      unfold step
      simp only [hb, Bool.false_eq_true, false_and, if_false]
      split_ifs
      · rw [Dist.ex_bind, F.ex_qPick_fresh pick]
        refine sum_le_one_value (F.muPick_nonneg u) (some z) ?_ fun x c => ?_
        · rw [Dist.ex_pure]; exact F.nb_le_one _ _ _
        · rw [Dist.ex_pure]
          exact nopick _ x _ c fun j e => of_decide_eq_true e
      · rw [Dist.ex_bind, F.ex_qPick_fresh pick]
        refine sum_le_one_value (F.muPick_nonneg u) (some z) ?_ fun x c => ?_
        · rw [Dist.ex_pure]; exact F.nb_le_one _ _ _
        · rw [Dist.ex_pure]
          exact nopick _ x _ c fun j e => of_decide_eq_true e
    · by_cases r : 0 < F.q u
      swap
      · have : F.step u true s = Dist.pure (false, F.mark s u fun _ => false) := by
          unfold step
          rw [if_neg r]
          rfl
        rw [this, Dist.ex_pure, zero _ _ (by rw [pz]; simp)]
        have := F.J_nonneg hz
        unfold J at this
        rwa [if_pos pz] at this
      have wupos := F.w_pos_of_reg r
      have mpos := F.mass_reg_pos r
      have : F.step u true s = Dist.bind (F.qPick u s) fun p => Dist.bind (F.qCoin u p.2) fun c =>
          Dist.pure (F.isP u && c.1, F.mark c.2 u fun j => c.1 && decide (p.1 = some j)) := by
        unfold step
        rw [if_pos r, if_neg (by simp [hb])]
        rfl
      rw [this, Dist.ex_bind, F.ex_qPick_fresh pick]
      have mC : F.muCoin u true = F.q u / F.w u := by simp [muCoin]
      have inner : ∀ x : Option V, Dist.ex (Dist.bind (F.qCoin u { s with pick := Function.update s.pick u (some x) })
            fun c => Dist.pure (F.isP u && c.1, F.mark c.2 u fun j => c.1 && decide (x = some j)))
            (F.nb u z) ≤ if x = some z then F.q u / F.w u else 0 := by
        intro x
        rw [Dist.ex_bind, F.ex_qCoin_fresh (s := { s with pick := Function.update s.pick u (some x) }) coinu]
        split_ifs with cx
        · rw [← mC]
          refine sum_le_one_value (F.muCoin_nonneg u) true ?_ fun t c => ?_
          · rw [Dist.ex_pure]; exact F.nb_le_one _ _ _
          · have : t = false := by simpa using c
            subst this
            rw [Dist.ex_pure]
            simp only [hb, Bool.false_and]
            exact (zero _ _ (by rw [pz]; simp)).le
        · refine sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (F.muCoin_nonneg u t) ?_
          rw [Dist.ex_pure]
          simp only [hb, Bool.false_and]
          exact nopick _ x _ cx fun j e => of_decide_eq_true (Bool.and_eq_true _ _ ▸ e).2
      have bound : ∑ x, F.muPick u x * Dist.ex (Dist.bind (F.qCoin u { s with pick := Function.update s.pick u (some x) })
            fun c => Dist.pure (F.isP u && c.1, F.mark c.2 u fun j => c.1 && decide (x = some j)))
            (F.nb u z) ≤ F.muPick u (some z) * (F.q u / F.w u) := by
        refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (inner x) (F.muPick_nonneg u x)).trans
          (le_of_eq ?_)
        simp [mul_ite]
      refine bound.trans ?_
      rw [mP, if_pos r]
      have e : F.w z / F.mass u * (F.q u / F.w u) = F.q u * F.w z / (F.w u * F.mass u) := by
        field_simp
      split_ifs with w23
      · rw [e, div_le_iff₀ (mul_pos wupos mpos)]
        have c : F.mass u = 1 + F.q u - F.w u := by have := F.reg' r; linarith
        have key : F.q u ≤ F.w u * F.mass u := by
          rw [c]
          nlinarith [mul_nonneg (sub_nonneg.2 (F.w_le u)) (sub_nonneg.2 (F.q_le u))]
        have := mul_le_mul_of_nonneg_right key (F.w_nonneg z)
        nlinarith [mul_nonneg (mul_nonneg wupos.le mpos.le) (F.w_nonneg z)]
      · exact e.le
  · -- `u` in `P`, `z` outside `P` with a heavy edge
    rw [hb, Bool.not_true] at pz
    have wz : 2 / 3 < F.w z := by
      have := hzw
      unfold sigW at this
      rwa [pz, if_neg Bool.false_ne_true] at this
    have tot : F.w u + F.w z ≤ 1 + F.q u := by
      by_cases r : 0 < F.q u
      · have := F.reg' r; linarith
      · have := F.ord' r; have := F.q_nonneg u; linarith
    have wu : F.w u < 1 / 2 := by
      have := F.q_small u hb
      linarith
    have af : a = false := by
      by_cases h : F.par u = none
      · exact (root h).1
      cases a
      · rfl
      refine absurd ?_ (unsig h hb.symm)
      unfold sigW
      rwa [hb, if_pos rfl]
    subst af
    have heavy : F.sigW z := hzw
    have zdone : s.pres z = some (F.isP z) → s.done z = true := fun h => J0.sig z ⟨h, heavy⟩ (by simp)
    by_cases r : 0 < F.q u
    · -- regular: nothing is launched here
      rw [if_pos ⟨r, rfl⟩]
      unfold step
      rw [if_pos r]
      simp only [Bool.false_eq_true, if_false]
      by_cases hg : F.isP u = true ∧ s.pick u = none
      · rw [if_pos hg, Dist.ex_pure]
        unfold nb
        rw [if_neg]
        rintro ⟨-, c⟩
        obtain ⟨-, sj, dj⟩ := F.nxt_spec c
        simp only [Function.update_of_ne zu] at dj
        rw [zdone sj.1] at dj
        exact Bool.noConfusion dj
      · rw [if_neg hg]
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 fun c => hg ⟨hb, c⟩
        have : F.qPick u s = Dist.pure (x, s) := by unfold qPick; rw [hx]
        rw [this, Dist.ex_bind, Dist.ex_pure, Dist.ex_pure]
        unfold nb
        rw [if_neg]
        rintro ⟨-, c⟩
        obtain ⟨-, sj, dj⟩ := F.nxt_spec c
        have s1 := sj.1
        rw [mark_pres, if_pos hz, pz, Option.some.injEq, decide_eq_false_iff_not] at s1
        have := J0.prep u x z r hb hx hz wz s1 (by simp)
        change Function.update s.done u true z = false at dj
        rw [Function.update_of_ne zu, this] at dj
        exact Bool.noConfusion dj
    · rw [if_neg fun c => r c.1]
      have pick : s.pick u = none := J0.pick u hu fun c => r c.1
      have pend : F.pending u s := by
        unfold pending
        rw [if_neg fun c => r c.1]
        exact hu
      have Pe : F.pot u z s = F.J u z := if_pos pend
      have : F.step u false s = Dist.bind (F.qPick u s) fun p =>
          Dist.pure (false, F.mark p.2 u fun j => decide (p.1 = some j)) := by
        unfold step
        rw [if_neg r]
        rfl
      rw [this, Dist.ex_bind, F.ex_qPick_fresh pick, Pe]
      have w1 : 0 < 1 - F.w u := by linarith
      have mP : F.muPick u (some z) = F.w z / (1 - F.w u) := by
        simp [muPick, hz, r]
      have le1 : ∀ x : Option V, Dist.ex (Dist.pure (false, F.mark { s with pick := Function.update s.pick u (some x) } u
            fun j => decide (x = some j))) (F.nb u z) ≤ if x = some z then 0 else 1 := by
        intro x
        rw [Dist.ex_pure]
        split_ifs with c
        · exact (zero _ _ (by rw [pz]; simp [c])).le
        · exact F.nb_le_one _ _ _
      refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le1 x) (F.muPick_nonneg u x)).trans
        (le_of_eq ?_)
      have split : ∑ x, F.muPick u x * (if x = some z then (0 : ℝ) else 1) =
          (∑ x, F.muPick u x) - F.muPick u (some z) := by
        have e : ∀ x, F.muPick u x * (if x = some z then (0 : ℝ) else 1) =
            F.muPick u x - (if x = some z then F.muPick u (some z) else 0) := by
          intro x
          split_ifs with c
          · rw [c]; ring
          · ring
        simp only [e]
        rw [sum_sub_distrib]
        simp
      rw [split, F.muPick_sum, mP]
      unfold J
      rw [if_neg (by rw [pz]; simp), if_neg r, eq_div_iff w1.ne', sub_mul, one_mul,
        div_mul_cancel₀ _ w1.ne']
      ring

/-- Two children of a regular vertex of `P` cannot both be heavy. -/
lemma heavy_unique {h z z' : V} (hP : F.isP h = true) (hz : F.par z = some h) (hz' : F.par z' = some h)
    (w : 2 / 3 < F.w z) (w' : 2 / 3 < F.w z') : z = z' := by
  by_contra ne
  have two : F.w z + F.w z' ≤ F.mass h := by
    unfold mass
    rw [← sum_pair ne]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => F.w_nonneg x
    rcases mem_insert.1 hx with rfl | hx
    · exact F.mem_ch.2 hz
    · rw [mem_singleton] at hx; subst hx; exact F.mem_ch.2 hz'
  have qs := F.q_small h hP
  have w0 := F.w_nonneg h
  by_cases r : 0 < F.q h
  · have := F.reg' r; linarith
  · have := F.ord' r; linarith

/-- The probabilities of the preparation trial of `h`, written as an average over `pick h` of what the chain
of the heavy child does. -/
lemma ex_prep {s : State V} {h : V} (J0 : F.Inv none s) (c : 0 < F.q h ∧ F.isP h = true ∧ s.pick h = none)
    (f : Out V → ℝ) :
    Dist.ex (F.run s (.prep h)) f = ∑ x, F.muPick h x *
      (if hz : ∃ z, F.par z = some h ∧ 2 / 3 < F.w z ∧ x ≠ some z ∧ s.done z = false then
        Dist.ex (F.chain F.fuel hz.choose false
            { s with
              pick := Function.update s.pick h (some x)
              pres := Function.update s.pres hz.choose (some false) })
          (fun o => f ⟨o.st, hz.choose :: o.sent, o.ann⟩)
      else f ⟨{ s with pick := Function.update s.pick h (some x) }, [], none⟩) := by
  simp only [run, if_pos c]
  rw [Dist.ex_bind, F.ex_qPick_fresh c.2.2]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  dsimp only
  split_ifs with hz
  · rw [Dist.ex_bind]
    exact Dist.ex_congr fun o _ => by rw [Dist.ex_pure]
  · rw [Dist.ex_pure]

lemma ready_prep' {s : State V} {h z : V} {x : Option V} (J0 : F.Inv none s)
    (c : 0 < F.q h ∧ F.isP h = true ∧ s.pick h = none) (hz : F.par z = some h) (hw : 2 / 3 < F.w z)
    (hx : x ≠ some z) (dz : s.done z = false) :
    F.Ready z { s with
      pick := Function.update s.pick h (some x)
      pres := Function.update s.pres z (some false) } := by
  have P : PickOK h s (x, { s with pick := Function.update s.pick h (some x) }) :=
    ⟨rfl, rfl, rfl, by simp, fun u hu => by simp [Function.update_of_ne hu]⟩
  exact (F.ready_prep (d := x) J0 c.1 c.2.1 P hz hw hx dz).1

/-- One trial: what it sends to `z` is paid by what it sends to `u = par z` and by the potential. -/
lemma run_potential {u z : V} (hz : F.par z = some u) (hzw : F.sigW z) (s : State V) (e : Trial V)
    (J0 : F.Inv none s) : ∀ o ∈ F.run s e,
      F.pSig s e z + F.pot u z o.2.st ≤ F.R u z * F.pSig s e u + F.pot u z s := by
  intro o ho
  have E := (F.run_spec s J0 e o ho).2
  have mono := F.pot_mono hz E
  have nnSig : ∀ y, 0 ≤ F.pSig s e y := fun y =>
    Dist.ex_nonneg (F.nn_run s e) fun _ _ => by unfold hit; split_ifs <;> norm_num
  have R0 := F.R_nonneg u z
  have pz : F.isP z = !F.isP u := F.isP_par z u hz
  have zw : if F.isP z = true then F.w z < 1 / 2 else 2 / 3 < F.w z := hzw
  -- the easy case: nothing is sent to `z`
  have nothing : F.pSig s e z = 0 →
      F.pSig s e z + F.pot u z o.2.st ≤ F.R u z * F.pSig s e u + F.pot u z s := by
    intro h0
    rw [h0, zero_add]
    exact le_trans mono (le_add_of_nonneg_left (mul_nonneg R0 (nnSig u)))
  have fromAbove : F.pSig s e z ≤ F.R u z * F.pSig s e u →
      F.pSig s e z + F.pot u z o.2.st ≤ F.R u z * F.pSig s e u + F.pot u z s :=
    fun h => add_le_add h mono
  rcases e with h | v
  · by_cases c : 0 < F.q h ∧ F.isP h = true ∧ s.pick h = none
    swap
    · refine nothing ?_
      unfold pSig
      simp only [run, if_neg c, Dist.ex_pure, hit, List.not_mem_nil, if_false]
    rcases eq_or_ne h u with hu | hu
    · -- the preparation of `u` itself
      subst hu
      have pzf : F.isP z = false := by rw [pz, c.2.1]; rfl
      have wz : 2 / 3 < F.w z := by rwa [pzf, if_neg Bool.false_ne_true] at zw
      have pend : F.pending h s := by
        unfold pending; rw [if_pos ⟨c.1, c.2.1⟩]; exact c.2.2
      have gone : F.pot h z o.2.st = 0 := by
        refine if_neg ?_
        unfold pending
        rw [if_pos ⟨c.1, c.2.1⟩]
        intro hn
        -- `pick h` is read by this trial and stays known
        have ho' := ho
        simp only [run, if_pos c] at ho'
        obtain ⟨p, hp, c1, hc1, e1⟩ := Dist.mem_bind ho'
        have P := F.qPick_spec h s p hp
        rw [e1] at hn
        have known : p.2.2.pick h ≠ none := by rw [P.val]; simp
        split_ifs at hc1 with hz'
        · obtain ⟨q, hq, c2, hc2, e2⟩ := Dist.mem_bind hc1
          simp only [Dist.pure, List.mem_singleton] at hc2
          rw [e2, hc2] at hn
          obtain ⟨h1, h2, h3, h4⟩ := hz'.choose_spec
          have R := (F.ready_prep (d := p.2.1) J0 c.1 c.2.1 P h1 h2 h3 h4).1
          exact known ((F.chain_spec F.fuel _ false _ (by omega) R q hq).2.1.pick h hn)
        · simp only [Dist.pure, List.mem_singleton] at hc1
          rw [hc1] at hn
          exact known hn
      have le : F.pSig s (.prep h) z ≤ F.J h z := by
        unfold pSig
        rw [F.ex_prep J0 c]
        have mP : F.muPick h (some z) = F.w z / F.mass h := by simp [muPick, hz, c.1]
        refine (sum_le_sum (g := fun x => F.muPick h x * (if x = some z then (0 : ℝ) else 1))
          fun x _ => mul_le_mul_of_nonneg_left ?_ (F.muPick_nonneg h x)).trans (le_of_eq ?_)
        · split_ifs with ex cx cx
          · obtain ⟨h1, h2, h3, -⟩ := ex.choose_spec
            have : ex.choose = z := F.heavy_unique c.2.1 h1 hz h2 wz
            rw [this, cx] at h3
            exact absurd rfl h3
          · refine le_trans (Dist.ex_mono (F.nn_chain _ _ _ _) (g := fun _ => (1 : ℝ)) fun q _ => ?_)
              (le_of_eq (F.ex_chain_one _ _ _ _))
            unfold hit; split_ifs <;> norm_num
          · simp [hit]
          · simp [hit]
        · have m0 := (F.mass_reg_pos c.1).ne'
          have split : ∑ x, F.muPick h x * (if x = some z then (0 : ℝ) else 1) =
              (∑ x, F.muPick h x) - F.muPick h (some z) := by
            have e : ∀ x, F.muPick h x * (if x = some z then (0 : ℝ) else 1) =
                F.muPick h x - (if x = some z then F.muPick h (some z) else 0) := by
              intro x
              split_ifs with cx
              · rw [cx]; ring
              · ring
            simp only [e]
            rw [sum_sub_distrib]
            simp
          rw [split, F.muPick_sum, mP]
          unfold J
          rw [if_neg (by rw [pzf]; simp), if_pos c.1, eq_div_iff m0, sub_mul, one_mul,
            div_mul_cancel₀ _ m0]
      rw [gone, add_zero]
      have : F.pot h z s = F.J h z := if_pos pend
      rw [this]
      exact le_trans le (le_add_of_nonneg_left (mul_nonneg R0 (nnSig h)))
    · -- a preparation above or elsewhere
      refine fromAbove ?_
      unfold pSig
      rw [F.ex_prep J0 c, F.ex_prep J0 c, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (F.muPick_nonneg h x)
      split_ifs with ex
      swap
      · simp [hit]
      obtain ⟨h1, h2, h3, h4⟩ := ex.choose_spec
      have rd := F.ready_prep' J0 c h1 h2 h3 h4
      have zne : z ≠ ex.choose := fun k => by
        rw [← k, hz, Option.some.injEq] at h1
        exact hu h1.symm
      have lz : ∀ t : State V, Dist.ex (F.chain F.fuel ex.choose false t)
            (fun o => hit z ⟨o.st, ex.choose :: o.sent, o.ann⟩) =
          Dist.ex (F.chain F.fuel ex.choose false t) (hit z) := fun t =>
        Dist.ex_congr fun q _ => by simp [hit, List.mem_cons, zne]
      rw [lz]
      have P0 : F.isP ex.choose = false := by rw [F.isP_par _ h h1, c.2.1]; rfl
      have cs := F.chain_sig hz zw F.fuel ex.choose _ (by omega) rd
      rcases eq_or_ne ex.choose u with k | k
      · have one : Dist.ex (F.chain F.fuel ex.choose false
              { s with
                pick := Function.update s.pick h (some x)
                pres := Function.update s.pres ex.choose (some false) })
            (fun o => hit u ⟨o.st, ex.choose :: o.sent, o.ann⟩) = 1 := by
          rw [Dist.ex_congr (g := fun _ => (1 : ℝ)) fun q _ => by
            unfold hit; rw [if_pos (by rw [k]; exact List.mem_cons_self)]]
          exact F.ex_chain_one _ _ _ _
        rw [one, mul_one]
        have := cs.1 k
        rwa [P0] at this
      · have lu : Dist.ex (F.chain F.fuel ex.choose false
              { s with
                pick := Function.update s.pick h (some x)
                pres := Function.update s.pres ex.choose (some false) })
            (fun o => hit u ⟨o.st, ex.choose :: o.sent, o.ann⟩) =
            Dist.ex (F.chain F.fuel ex.choose false
              { s with
                pick := Function.update s.pick h (some x)
                pres := Function.update s.pres ex.choose (some false) }) (hit u) :=
          Dist.ex_congr fun q _ => by simp [hit, List.mem_cons, k.symm]
        rw [lu]
        exact cs.2 false k zne.symm
  · by_cases d : s.done v = false
    swap
    · refine nothing ?_
      unfold pSig
      simp only [run, if_neg d, Dist.ex_pure, hit, List.not_mem_nil, if_false]
    cases ha : (if F.par v = none then some false else s.pres v) with
    | none =>
      refine nothing ?_
      unfold pSig
      simp only [run, if_pos d, ha, Dist.ex_pure, hit, List.not_mem_nil, if_false]
    | some a =>
      have er : F.run s (.loc v) = F.chain F.fuel v a s := by simp only [run, if_pos d, ha]
      have rd := F.ready_of_inv J0 d
      rcases eq_or_ne v u with k | k
      · subst k
        have le : F.pSig s (.loc v) z ≤ if 0 < F.q v ∧ F.isP v = true then 0 else F.pot v z s := by
          unfold pSig
          rw [er]
          refine le_trans ?_ (F.step_launch hz hzw J0 d ha)
          exact F.chain_first hz (univ.sup F.depth) a s (by unfold fuel; omega) rd
        by_cases rp : 0 < F.q v ∧ F.isP v = true
        · rw [if_pos rp] at le
          exact nothing (le_antisymm le (nnSig z))
        rw [if_neg rp] at le
        have gone : F.pot v z o.2.st = 0 := by
          have ho' := ho
          rw [er] at ho'
          have dn := F.chain_done F.fuel v a s (by omega) rd o ho'
          refine if_neg ?_
          unfold pending
          rw [if_neg rp, dn]
          simp
        rw [gone, add_zero]
        exact le_trans le (le_add_of_nonneg_left (mul_nonneg R0 (nnSig v)))
      · rcases eq_or_ne v z with k' | k'
        · refine nothing ?_
          unfold pSig
          rw [er]
          refine (Dist.ex_congr (g := fun _ => (0 : ℝ)) fun q hq => ?_).trans (by simp [Dist.ex])
          unfold hit
          rw [if_neg]
          intro c
          have := (F.chain_spec F.fuel v a s (by omega) rd q hq).2.2 z c
          rw [k'] at this
          exact lt_irrefl _ this
        · refine fromAbove ?_
          unfold pSig
          rw [er]
          exact (F.chain_sig hz zw F.fuel v s (by omega) rd).2 a k k'

end Combined.Draw.SForest
