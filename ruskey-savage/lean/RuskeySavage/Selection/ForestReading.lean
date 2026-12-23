module

public import RuskeySavage.Selection.ReadingChain

@[expose] public section

/-!
# The word of a reading

`CertFam F qb` is a family of rooted forests (same parents as `F`), indexed by a certificate, whose mixture
selects like `F` and whose double probabilities in the announced parity are at most `qb`. The reading word of such a
family has:

* `law`: the selection and the announced doubles have the law of the family;
* `late_exp`: the announcements made in late positions are rare (`ρ = (1 - Δ) ^ m`);
* `danger`: along every word of positive mass, the early probabilities of the letters announcing a given
  vertex add up to at most `m Δ 3 qb`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable instance : DecidableEq (SForest.State V) := Classical.decEq _

noncomputable instance : Fintype (SForest.State V) :=
  Fintype.ofInjective (fun s => (s.pick, s.coin, s.pres, s.done)) fun a b h => by
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h1 h2 h3 h4
    rfl

/-- A letter: waiting (`none`), the outcome of a trial, or a certificate. -/
abbrev Letter (V : Type*) := Option (SForest.State V × Option V ⊕ Finset V)

instance : Zero (Letter V) := ⟨none⟩

noncomputable instance : DecidableEq (Letter V) := Classical.decEq _

lemma sum_letter (f : Letter V → ℝ) :
    ∑ a, f a = f none + ((∑ o, f (some (Sum.inl o))) + ∑ c, f (some (Sum.inr c))) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]

namespace SForest

variable (F : SForest V)

lemma ex_run_one (s : State V) (e : Trial V) : Dist.ex (F.run s e) (fun _ => 1) = 1 := by
  rcases e with h | v
  · simp only [run]
    split_ifs
    · rw [Dist.ex_bind]
      refine Eq.trans (Dist.ex_congr fun r _ => ?_) (F.ex_const_one_qPick h s)
      split_ifs
      · rw [Dist.ex_bind]
        refine Eq.trans (Dist.ex_congr fun o _ => ?_) (F.ex_chain_one _ _ _ _)
        rw [Dist.ex_pure]
      · rw [Dist.ex_pure]
    · rw [Dist.ex_pure]
  · simp only [run]
    split_ifs
    all_goals first
      | rw [Dist.ex_pure]
      | (split <;> first | exact F.ex_chain_one _ _ _ _ | rw [Dist.ex_pure])

lemma ann_chain (z : V) (n : ℕ) : ∀ (v : V) (a : Bool) (s : State V), ∀ o ∈ F.chain n v a s,
    o.2.ann = some z → 0 < F.q z ∧ F.isP z = true := by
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
      unfold step at hr
      split_ifs at hr with h1 h2 h3 h4
      · simp only [Dist.pure, List.mem_singleton] at hr
        rw [hr] at told
        exact absurd told (by simp)
      · obtain ⟨p, -, c1, hc1, e1⟩ := Dist.mem_bind hr
        obtain ⟨p2, -, c2, hc2, e2⟩ := Dist.mem_bind hc1
        simp only [Dist.pure, List.mem_singleton] at hc2
        rw [e1, e2, hc2] at told
        change (F.isP v && p2.2.1) = true at told
        rw [Bool.and_eq_true] at told
        exact ⟨h1, told.1⟩
      · obtain ⟨p, -, c1, hc1, e1⟩ := Dist.mem_bind hr
        simp only [Dist.pure, List.mem_singleton] at hc1
        rw [e1, hc1] at told
        exact absurd told (by simp)
      · simp only [Dist.pure, List.mem_singleton] at hr
        rw [hr] at told
        exact absurd told (by simp)
      · obtain ⟨p, -, c1, hc1, e1⟩ := Dist.mem_bind hr
        simp only [Dist.pure, List.mem_singleton] at hc1
        rw [e1, hc1] at told
        exact absurd told (by simp)
    · split at hc
      · simp only [Dist.pure, List.mem_singleton] at hc
        subst hc
        rw [e] at h
        exact absurd h (by simp)
      · obtain ⟨p, hp, c1, hc1, e1⟩ := Dist.mem_bind hc
        simp only [Dist.pure, List.mem_singleton] at hc1
        subst hc1
        rw [e, e1] at h
        exact ih _ _ _ p hp h

lemma ann_run (z : V) (s : State V) (e : Trial V) : ∀ o ∈ F.run s e,
    o.2.ann = some z → 0 < F.q z ∧ F.isP z = true := by
  intro o ho h
  rcases e with g | v
  · simp only [run] at ho
    split_ifs at ho with c
    · obtain ⟨p, -, c1, hc1, e1⟩ := Dist.mem_bind ho
      split_ifs at hc1 with hz
      · obtain ⟨q, hq, c2, hc2, e2⟩ := Dist.mem_bind hc1
        simp only [Dist.pure, List.mem_singleton] at hc2
        subst hc2
        rw [e1, e2] at h
        exact F.ann_chain z _ _ _ _ q hq h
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
      · exact F.ann_chain z _ _ _ _ o ho h
      · simp only [Dist.pure, List.mem_singleton] at ho
        subst ho; exact absurd h (by simp)

open Classical in
/-- Law of the outcome (new state, announced double) of a trial. -/
noncomputable def pE (s : State V) (e : Trial V) (o : State V × Option V) : ℝ :=
  Dist.ex (F.run s e) fun r => if (r.st, r.ann) = o then 1 else 0

lemma pE_nonneg (s : State V) (e : Trial V) (o : State V × Option V) : 0 ≤ F.pE s e o :=
  Dist.ex_nonneg (F.nn_run s e) fun _ _ => by split_ifs <;> norm_num

lemma ex_sum {α ι : Type*} (l : List (ℝ × α)) (t : Finset ι) (f : ι → α → ℝ) :
    Dist.ex l (fun a => ∑ i ∈ t, f i a) = ∑ i ∈ t, Dist.ex l (f i) := by
  induction l with
  | nil => simp [Dist.ex]
  | cons a l ih =>
    simp only [Dist.ex, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_sum, sum_add_distrib]

lemma sum_pE_mul (s : State V) (e : Trial V) (g : State V × Option V → ℝ) :
    ∑ o, F.pE s e o * g o = Dist.ex (F.run s e) fun r => g (r.st, r.ann) := by
  classical
  have : ∀ o, F.pE s e o * g o =
      Dist.ex (F.run s e) fun r => g o * (if (r.st, r.ann) = o then 1 else 0) := by
    intro o
    rw [Dist.ex_const_mul, mul_comm]
    rfl
  simp only [this]
  rw [← ex_sum]
  refine Dist.ex_congr fun r _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq univ, if_pos (mem_univ _)]

lemma sum_pE (s : State V) (e : Trial V) : ∑ o, F.pE s e o = 1 := by
  have := F.sum_pE_mul s e fun _ => 1
  simp only [mul_one] at this
  rw [this, F.ex_run_one]

lemma exists_of_pE {s : State V} {e : Trial V} {o : State V × Option V} (h : 0 < F.pE s e o) :
    ∃ r ∈ F.run s e, r.2.st = o.1 := by
  classical
  by_contra c
  push Not at c
  have : F.pE s e o = 0 := by
    unfold pE
    refine (Dist.ex_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_).trans (by simp [Dist.ex])
    rw [if_neg fun q => c r hr (by rw [← q])]
  exact h.ne' this

end SForest

/-! ## Families of forests -/

open SForest

/-- A family of rooted forests indexed by the certificates (the certificate lemma). -/
structure CertFam (F : SForest V) (qb : ℝ) where
  κ : Finset V → ℝ
  G : Finset V → SForest V
  κ_nn : ∀ c, 0 ≤ κ c
  κ_sum : ∑ c, κ c = 1
  par_eq : ∀ c, (G c).par = F.par
  depth_eq : ∀ c, (G c).depth = F.depth
  isP_eq : ∀ c, (G c).isP = F.isP
  qpos : ∀ c v, 0 < (G c).q v → 0 < F.q v
  /-- only in the announced parity: it fails elsewhere for the certificates of the certificate lemma -/
  q_le : ∀ c v, (G c).isP v = true → (G c).q v ≤ qb
  mix : ∀ S ⊆ F.nonroot,
    ∑ c, κ c * ∏ u, (G c).kern u (decide (u ∈ S)) S = ∏ u, F.kern u (decide (u ∈ S)) S

/-! ## The reading chain -/

/-- The state of a reading word. -/
structure RS (V : Type*) where
  c : Finset V
  s : State V
  rev : Bool
  early : Finset V
  late : Finset V

def RS.init : RS V := ⟨∅, SForest.init, false, ∅, ∅⟩

/-- The state after the outcome `o`. -/
def RS.put (σ : RS V) (o : State V × Option V) (isLate : Bool) : RS V :=
  ⟨σ.c, o.1, true, if isLate then σ.early else σ.early ∪ o.2.toFinset,
    if isLate then σ.late ∪ o.2.toFinset else σ.late⟩

def RS.fresh (σ : RS V) : RS V := { σ with rev := false }

variable {F : SForest V} {qb : ℝ} (K : CertFam F qb) (es : List (Trial V)) (m : ℕ) (Δ : ℝ)

/-- The kernel of a position. -/
noncomputable def rk (t : ℕ) (σ : RS V) (a : Letter V) : ℝ :=
  if t = 0 then (match a with
    | some (Sum.inr c) => K.κ c
    | _ => 0)
  else match es[(t - 1) / (m + 1)]? with
    | none => if a = none then 1 else 0
    | some e =>
      if σ.rev = true then (if a = none then 1 else 0)
      else if (t - 1) % (m + 1) < m then (match a with
        | none => 1 - Δ
        | some (Sum.inl o) => Δ * (K.G σ.c).pE σ.s e o
        | some (Sum.inr _) => 0)
      else (match a with
        | some (Sum.inl o) => (K.G σ.c).pE σ.s e o
        | _ => 0)

/-- The transition of a position. -/
def ru (t : ℕ) (σ : RS V) (a : Letter V) : RS V :=
  if t = 0 then (match a with
    | some (Sum.inr c) => { σ with c := c }
    | _ => σ)
  else
    let σ' := match a with
      | some (Sum.inl o) => σ.put o (decide (¬ (t - 1) % (m + 1) < m))
      | _ => σ
    if (t - 1) % (m + 1) = m then σ'.fresh else σ'

/-- The length of a reading word. -/
def rlen : ℕ := es.length * (m + 1) + 1

lemma rk_nonneg (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) (t : ℕ) (σ : RS V) (a : Letter V) : 0 ≤ rk K es m Δ t σ a := by
  unfold rk
  have p := fun e o => (K.G σ.c).pE_nonneg σ.s e o
  by_cases t0 : t = 0
  · rw [if_pos t0]
    split
    exacts [K.κ_nn _, le_rfl]
  rw [if_neg t0]
  split
  · split_ifs <;> norm_num
  · split_ifs
    · norm_num
    · norm_num
    · split
      · linarith
      · exact mul_nonneg h0 (p _ _)
      · exact le_rfl
    · split
      exacts [p _ _, le_rfl]

lemma rk_sum (t : ℕ) (σ : RS V) : ∑ a, rk K es m Δ t σ a = 1 := by
  rw [sum_letter]
  unfold rk
  by_cases t0 : t = 0
  · simp only [if_pos t0, sum_const_zero, zero_add, K.κ_sum]
  simp only [if_neg t0]
  cases es[(t - 1) / (m + 1)]? with
  | none => simp
  | some e =>
    by_cases r : σ.rev = true
    · simp [r]
    simp only [if_neg r]
    by_cases c : (t - 1) % (m + 1) < m
    · simp only [if_pos c, ← mul_sum, (K.G σ.c).sum_pE, sum_const_zero]; ring
    · simp only [if_neg c, (K.G σ.c).sum_pE, sum_const_zero]; ring

/-! ## Unfolding the positions of one trial -/

lemma pos_divmod {m i s : ℕ} (h : s ≤ m) :
    (1 + i * (m + 1) + s - 1) / (m + 1) = i ∧ (1 + i * (m + 1) + s - 1) % (m + 1) = s := by
  have e : 1 + i * (m + 1) + s - 1 = s + i * (m + 1) := by omega
  rw [e]
  constructor
  · rw [Nat.add_mul_div_right _ _ (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

variable (g : RS V → ℝ)

/-- After the outcome is revealed, the rest of the trial is idle. -/
lemma cex_idle (i : ℕ) {e : Trial V} (he : es[i]? = some e) (n : ℕ) : ∀ (j s : ℕ), s + j = m →
    ∀ σ : RS V, σ.rev = true →
    cex (rk K es m Δ) (ru m) g (j + 1 + n) (1 + i * (m + 1) + s) σ =
      cex (rk K es m Δ) (ru m) g n (1 + i * (m + 1) + m + 1) σ.fresh := by
  intro j
  induction j with
  | zero =>
    intro s hs σ r
    obtain ⟨d, md⟩ := pos_divmod (m := m) (i := i) (s := s) (by omega)
    have t0 : 1 + i * (m + 1) + s ≠ 0 := by omega
    have sm : s = m := by omega
    rw [show 0 + 1 + n = n + 1 by omega]
    rw [cex, sum_letter]
    simp only [rk, ru, if_neg t0, d, md, he, r, if_true, if_pos sm]
    simp [sm]
  | succ j ih =>
    intro s hs σ r
    obtain ⟨d, md⟩ := pos_divmod (m := m) (i := i) (s := s) (by omega)
    have t0 : 1 + i * (m + 1) + s ≠ 0 := by omega
    have sm : s ≠ m := by omega
    rw [show j + 1 + 1 + n = (j + 1 + n) + 1 by omega]
    rw [cex, sum_letter]
    simp only [rk, ru, if_neg t0, d, md, he, r, if_true, if_neg sm]
    simp only [reduceCtorEq, if_true, if_false, one_mul, zero_mul, sum_const_zero, add_zero]
    rw [show 1 + i * (m + 1) + s + 1 = 1 + i * (m + 1) + (s + 1) by omega]
    exact ih (s + 1) (by omega) σ r

/-- The positions of a trial whose outcome is not yet known. -/
lemma cex_fresh (i : ℕ) {e : Trial V} (he : es[i]? = some e) (n : ℕ) : ∀ (j s : ℕ), s + j = m →
    ∀ σ : RS V, σ.rev = false →
    cex (rk K es m Δ) (ru m) g (j + 1 + n) (1 + i * (m + 1) + s) σ =
      ∑ o, (K.G σ.c).pE σ.s e o *
        ((1 - (1 - Δ) ^ j) * cex (rk K es m Δ) (ru m) g n (1 + i * (m + 1) + m + 1) (σ.put o false).fresh +
          (1 - Δ) ^ j * cex (rk K es m Δ) (ru m) g n (1 + i * (m + 1) + m + 1) (σ.put o true).fresh) := by
  intro j
  induction j with
  | zero =>
    intro s hs σ r
    obtain ⟨d, md⟩ := pos_divmod (m := m) (i := i) (s := s) (by omega)
    have t0 : 1 + i * (m + 1) + s ≠ 0 := by omega
    have sm : s = m := by omega
    have sl : ¬ s < m := by omega
    rw [show 0 + 1 + n = n + 1 by omega]
    rw [cex, sum_letter]
    simp only [rk, ru, if_neg t0, d, md, he, r, Bool.false_eq_true, if_false, if_neg sl, if_pos sm,
      zero_mul, zero_add, sum_const_zero, add_zero]
    refine sum_congr rfl fun o _ => ?_
    simp [sl, sm]
  | succ j ih =>
    intro s hs σ r
    obtain ⟨d, md⟩ := pos_divmod (m := m) (i := i) (s := s) (by omega)
    have t0 : 1 + i * (m + 1) + s ≠ 0 := by omega
    have sm : s ≠ m := by omega
    have sl : s < m := by omega
    rw [show j + 1 + 1 + n = (j + 1 + n) + 1 by omega]
    rw [cex, sum_letter]
    simp only [rk, ru, if_neg t0, d, md, he, r, Bool.false_eq_true, if_false, if_pos sl, if_neg sm,
      zero_mul, sum_const_zero, add_zero]
    have nxt : 1 + i * (m + 1) + s + 1 = 1 + i * (m + 1) + (s + 1) := by omega
    have dec : decide (¬ s < m) = false := by simp [sl]
    rw [nxt, ih (s + 1) (by omega) σ r, mul_sum]
    have early : ∀ o, cex (rk K es m Δ) (ru m) g (j + 1 + n) (1 + i * (m + 1) + (s + 1))
          (σ.put o (decide (¬ s < m))) =
        cex (rk K es m Δ) (ru m) g n (1 + i * (m + 1) + m + 1) (σ.put o false).fresh := by
      intro o
      rw [dec]
      exact cex_idle K es m Δ g i he n j (s + 1) (by omega) _ rfl
    simp only [early]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun o _ => ?_
    rw [pow_succ]
    ring

/-- The value of the reading, trial by trial; `ρ = (1 - Δ) ^ m` is the probability of being late. -/
noncomputable def rv : List (Trial V) → RS V → ℝ
  | [], σ => g σ
  | e :: l, σ => ∑ o, (K.G σ.c).pE σ.s e o *
      ((1 - (1 - Δ) ^ m) * rv l (σ.put o false).fresh + (1 - Δ) ^ m * rv l (σ.put o true).fresh)

lemma cex_trials : ∀ (l : List (Trial V)) (i : ℕ), es.drop i = l → ∀ σ : RS V, σ.rev = false →
    cex (rk K es m Δ) (ru m) g (l.length * (m + 1)) (1 + i * (m + 1)) σ = rv K m Δ g l σ := by
  intro l
  induction l with
  | nil => intro i _ σ _; simp [cex, rv]
  | cons e l ih =>
    intro i h σ r
    have he : es[i]? = some e := by
      have := congrArg (fun x => x[0]?) h
      simpa using this
    have hl : es.drop (i + 1) = l := by
      have := congrArg (List.drop 1) h
      simpa [List.drop_drop] using this
    have len : (e :: l).length * (m + 1) = m + 1 + l.length * (m + 1) := by
      rw [List.length_cons]; ring
    have pos : 1 + i * (m + 1) + m + 1 = 1 + (i + 1) * (m + 1) := by ring
    have := cex_fresh K es m Δ g i he (l.length * (m + 1)) m 0 (by omega) σ r
    rw [add_zero] at this
    rw [len, this, rv, pos]
    refine sum_congr rfl fun o _ => ?_
    rw [ih (i + 1) hl _ rfl, ih (i + 1) hl _ rfl]

/-- The expectation of the final state of a reading word. -/
theorem sum_word : ∑ w : Fin (rlen es m) → Letter V,
      cprob (rk K es m Δ) (ru m) RS.init w * g (cst (ru m) RS.init w (rlen es m)) =
    ∑ c, K.κ c * rv K m Δ g es { (RS.init : RS V) with c := c } := by
  rw [sum_cprob g _ (rk K es m Δ) (ru m) RS.init]
  unfold rlen
  rw [cex, sum_letter]
  have z : rk K es m Δ 0 RS.init none = 0 := rfl
  have zl : ∀ o, rk K es m Δ 0 RS.init (some (Sum.inl o)) = 0 := fun _ => rfl
  have zr : ∀ c, rk K es m Δ 0 RS.init (some (Sum.inr c)) = K.κ c := fun _ => rfl
  simp only [z, zl, zr, zero_mul, sum_const_zero, zero_add]
  refine sum_congr rfl fun c _ => ?_
  congr 1
  have u : ru (V := V) m 0 RS.init (some (Sum.inr c)) = { (RS.init : RS V) with c := c } := rfl
  rw [u]
  have := cex_trials K es m Δ g es 0 rfl { (RS.init : RS V) with c := c } rfl
  simpa using this

/-! ## The law of the selection -/

lemma rv_law (h : Finset V → Finset V → ℝ) : ∀ (l : List (Trial V)) (σ : RS V),
    rv K m Δ (fun τ => h (sel τ.s) (τ.early ∪ τ.late)) l σ =
      Dist.ex ((K.G σ.c).runAll l σ.s)
        (fun r => h (sel r.1) (σ.early ∪ σ.late ∪ r.2.toFinset)) := by
  intro l
  induction l with
  | nil => intro σ; simp [rv, runAll]
  | cons e l ih =>
    intro σ
    set f : State V × Option V → ℝ := fun o =>
      Dist.ex ((K.G σ.c).runAll l o.1)
        (fun r => h (sel r.1) (σ.early ∪ σ.late ∪ o.2.toFinset ∪ r.2.toFinset)) with hf
    have both : ∀ o b, rv K m Δ (fun τ => h (sel τ.s) (τ.early ∪ τ.late)) l (σ.put o b).fresh = f o := by
      intro o b
      rw [ih]
      have u : (σ.put o b).fresh.early ∪ (σ.put o b).fresh.late = σ.early ∪ σ.late ∪ o.2.toFinset := by
        cases b <;> ext x <;> simp [RS.put, RS.fresh] <;> tauto
      rw [u]
      rfl
    rw [rv]
    simp only [both]
    have : ∀ o, (K.G σ.c).pE σ.s e o * ((1 - (1 - Δ) ^ m) * f o + (1 - Δ) ^ m * f o) =
        (K.G σ.c).pE σ.s e o * f o := fun o => by ring
    simp only [this]
    rw [(K.G σ.c).sum_pE_mul]
    simp only [runAll, Dist.ex_bind, Dist.ex_pure, hf]
    refine Dist.ex_congr fun o _ => Dist.ex_congr fun r _ => ?_
    congr 1
    cases o.2.ann <;> simp [List.toFinset_append, union_assoc]

/-- The final selection of a word and its announced doubles. -/
noncomputable def fsel (w : Fin (rlen es m) → Letter V) : Finset V :=
  sel (cst (ru m) RS.init w (rlen es m)).s

def flate (w : Fin (rlen es m) → Letter V) : Finset V := (cst (ru m) RS.init w (rlen es m)).late

def fann (w : Fin (rlen es m) → Letter V) : Finset V :=
  (cst (ru m) RS.init w (rlen es m)).early ∪ (cst (ru m) RS.init w (rlen es m)).late

/-- The probability of a reading word. -/
noncomputable def rp (w : Fin (rlen es m) → Letter V) : ℝ := cprob (rk K es m Δ) (ru m) RS.init w

lemma rp_nonneg (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) (w : Fin (rlen es m) → Letter V) : 0 ≤ rp K es m Δ w :=
  cprob_nonneg _ _ (rk_nonneg K es m Δ h0 h1) _ _

lemma rp_sum : ∑ w, rp K es m Δ w = 1 :=
  cprob_sum _ _ (rk_sum K es m Δ) _

section Orders

variable {up down : List V} (O : F.Orders up down)
include O

lemma orders_G (c : Finset V) : (K.G c).Orders up down :=
  ⟨O.up_all, O.down_all, by rw [K.depth_eq]; exact O.up_sorted, by rw [K.depth_eq]; exact O.down_sorted⟩

theorem law (h : Finset V → Finset V → ℝ) :
    ∑ w, rp K (trials up down) m Δ w * h (fsel _ m w) (fann _ m w) =
      ∑ c, K.κ c * ∑ P : V → Option V, ∑ C : V → Bool,
        (K.G c).hw P C * h ((K.G c).takenSet P C) ((K.G c).dblSet P C) := by
  have := sum_word K (trials up down) m Δ (fun τ => h (sel τ.s) (τ.early ∪ τ.late))
  change _ = _ at this
  refine this.trans (sum_congr rfl fun c _ => ?_)
  rw [rv_law, ← (K.G c).reading_law (orders_G K O c)]
  congr 1

lemma takenSet_nonroot (c : Finset V) (P : V → Option V) (C : V → Bool) :
    (K.G c).takenSet P C ⊆ F.nonroot := by
  intro j hj
  rw [F.mem_nonroot]
  intro r
  have r' : (K.G c).par j = none := by rw [K.par_eq]; exact r
  unfold takenSet at hj
  rw [mem_filter, (K.G c).taken_root P C r'] at hj
  exact Bool.noConfusion hj.2

/-- The selection has the law of the selection of `F`. -/
theorem law_sel (h : Finset V → ℝ) :
    ∑ w, rp K (trials up down) m Δ w * h (fsel _ m w) =
      ∑ S ∈ F.nonroot.powerset, (∏ u, F.kern u (decide (u ∈ S)) S) * h S := by
  classical
  rw [law K m Δ O fun S _ => h S]
  have one : ∀ c, ∑ P : V → Option V, ∑ C : V → Bool, (K.G c).hw P C * h ((K.G c).takenSet P C) =
      ∑ S ∈ F.nonroot.powerset, (∏ u, (K.G c).kern u (decide (u ∈ S)) S) * h S := by
    intro c
    have nr : (K.G c).nonroot = F.nonroot := by unfold nonroot; rw [K.par_eq]
    have : ∀ P C, (K.G c).hw P C * h ((K.G c).takenSet P C) = ∑ S ∈ F.nonroot.powerset,
        (K.G c).hw P C * (if (K.G c).takenSet P C = S then 1 else 0) * h S := by
      intro P C
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [sum_ite_eq F.nonroot.powerset, if_pos (mem_powerset.2 (takenSet_nonroot K O c P C))]
    simp only [this]
    rw [sum_congr rfl fun P _ => sum_comm, sum_comm]
    refine sum_congr rfl fun S hS => ?_
    rw [← (K.G c).takenSet_law (S := S) fun j hj => ?_, sum_mul]
    · exact sum_congr rfl fun P _ => by rw [sum_mul]
    · have := F.mem_nonroot.1 (mem_powerset.1 hS hj)
      rwa [K.par_eq]
  simp only [one, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S hS => ?_
  rw [← K.mix S (mem_powerset.1 hS), sum_mul]
  exact sum_congr rfl fun c _ => by ring

/-- A word of positive mass ends in a possible selection. -/
lemma support (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) {w : Fin (rlen (trials up down) m) → Letter V}
    (hw : 0 < rp K (trials up down) m Δ w) :
    ∃ c P C, 0 < (K.G c).hw P C ∧ (K.G c).takenSet P C = fsel _ m w ∧
      (K.G c).dblSet P C = fann _ m w := by
  classical
  by_contra no
  push Not at no
  have key := law K m Δ O fun S T => if S = fsel _ m w ∧ T = fann _ m w then (1 : ℝ) else 0
  have pos : 0 < ∑ w', rp K (trials up down) m Δ w' *
      (if fsel _ m w' = fsel _ m w ∧ fann _ m w' = fann _ m w then (1 : ℝ) else 0) := by
    refine lt_of_lt_of_le hw (le_trans (le_of_eq ?_) (single_le_sum
      (f := fun w' => rp K (trials up down) m Δ w' *
        (if fsel _ m w' = fsel _ m w ∧ fann _ m w' = fann _ m w then (1 : ℝ) else 0))
      (fun w' _ => mul_nonneg (rp_nonneg K _ m Δ h0 h1 _) (by split_ifs <;> norm_num)) (mem_univ w)))
    simp
  rw [key] at pos
  refine pos.ne' (sum_eq_zero fun c _ => ?_)
  refine mul_eq_zero_of_right _ (sum_eq_zero fun P _ => sum_eq_zero fun C _ => ?_)
  split_ifs with q
  · rw [mul_one]
    exact le_antisymm (not_lt.1 fun k => no c P C k q.1 q.2) ((K.G c).hw_nonneg P C)
  · rw [mul_zero]

/-! ## Late announcements -/

lemma rv_late (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) {b : ℝ} (hb : 1 ≤ b) (U : Finset V) :
    ∀ (l : List (Trial V)) (σ : RS V),
    rv K m Δ (fun τ => b ^ (τ.late ∩ U).card) l σ ≤
      b ^ (σ.late ∩ U).card * Dist.ex ((K.G σ.c).runAll l σ.s)
        (fun r => (r.2.map fun v => if v ∈ U then 1 + (b - 1) * (1 - Δ) ^ m else 1).prod) := by
  set ρ : ℝ := (1 - Δ) ^ m with hρ
  have ρ0 : 0 ≤ ρ := pow_nonneg (by linarith) _
  have ρ1 : ρ ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have b0 : 0 ≤ b := by linarith
  set d : V → ℝ := fun v => if v ∈ U then 1 + (b - 1) * ρ else 1 with hd
  have d0 : ∀ v, 0 ≤ d v := by
    intro v
    simp only [hd]
    split_ifs
    · have := mul_nonneg (by linarith : 0 ≤ b - 1) ρ0; linarith
    · norm_num
  intro l
  induction l with
  | nil => intro σ; simp [rv, runAll]
  | cons e l ih =>
    intro σ
    set X : State V × Option V → ℝ := fun o =>
      Dist.ex ((K.G σ.c).runAll l o.1) (fun r => (r.2.map d).prod) with hX
    have X0 : ∀ o, 0 ≤ X o := fun o => by
      refine Dist.ex_nonneg ((K.G σ.c).nn_runAll _ _) fun r _ => ?_
      refine List.prod_nonneg fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      exact d0 v
    set β : ℝ := b ^ (σ.late ∩ U).card with hβ
    have β0 : 0 ≤ β := pow_nonneg b0 _
    have step : ∀ o : State V × Option V,
        (1 - ρ) * rv K m Δ (fun τ => b ^ (τ.late ∩ U).card) l (σ.put o false).fresh +
          ρ * rv K m Δ (fun τ => b ^ (τ.late ∩ U).card) l (σ.put o true).fresh ≤
        β * ((o.2.toList.map d).prod * X o) := by
      intro o
      have e1 := ih (σ.put o false).fresh
      have e2 := ih (σ.put o true).fresh
      change _ ≤ β * X o at e1
      change _ ≤ b ^ ((σ.late ∪ o.2.toFinset) ∩ U).card * X o at e2
      have key : (1 - ρ) * β + ρ * b ^ ((σ.late ∪ o.2.toFinset) ∩ U).card ≤
          β * (o.2.toList.map d).prod := by
        cases ho : o.2 with
        | none => simp [hβ]; ring_nf; exact le_rfl
        | some z =>
          simp only [Option.toList_some, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one, Option.toFinset_some, hd]
          by_cases zU : z ∈ U
          · rw [if_pos zU]
            have c : ((σ.late ∪ {z}) ∩ U).card ≤ (σ.late ∩ U).card + 1 := by
              rw [union_inter_distrib_right]
              refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
              exact (card_le_card inter_subset_left).trans (by simp)
            have p := pow_le_pow_right₀ hb c
            rw [pow_succ] at p
            have := mul_le_mul_of_nonneg_left p ρ0
            nlinarith
          · rw [if_neg zU]
            have c : (σ.late ∪ {z}) ∩ U = σ.late ∩ U := by
              rw [union_inter_distrib_right, singleton_inter_of_notMem zU, union_empty]
            rw [c, ← hβ]
            linarith
      calc (1 - ρ) * rv K m Δ (fun τ => b ^ (τ.late ∩ U).card) l (σ.put o false).fresh +
              ρ * rv K m Δ (fun τ => b ^ (τ.late ∩ U).card) l (σ.put o true).fresh
          ≤ (1 - ρ) * (β * X o) + ρ * (b ^ ((σ.late ∪ o.2.toFinset) ∩ U).card * X o) :=
            add_le_add (mul_le_mul_of_nonneg_left e1 (by linarith)) (mul_le_mul_of_nonneg_left e2 ρ0)
        _ = ((1 - ρ) * β + ρ * b ^ ((σ.late ∪ o.2.toFinset) ∩ U).card) * X o := by ring
        _ ≤ β * (o.2.toList.map d).prod * X o := mul_le_mul_of_nonneg_right key (X0 o)
        _ = β * ((o.2.toList.map d).prod * X o) := by ring
    rw [rv]
    refine (sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (step o) ((K.G σ.c).pE_nonneg _ _ _)).trans
      (le_of_eq ?_)
    simp only [mul_left_comm _ β]
    rw [← mul_sum, (K.G σ.c).sum_pE_mul]
    congr 1
    simp only [runAll, Dist.ex_bind, Dist.ex_pure, hX]
    refine Dist.ex_congr fun o _ => ?_
    rw [← Dist.ex_const_mul]
    exact Dist.ex_congr fun r _ => by rw [List.map_append, List.prod_append]

/-- The late announcements have an exponential moment close to one. -/
theorem late_exp (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) {b : ℝ} (hb : 1 ≤ b) (U : Finset V) :
    ∑ w, rp K (trials up down) m Δ w * b ^ (flate _ m w ∩ U).card ≤
      (1 + (b - 1) * (1 - Δ) ^ m) ^ U.card := by
  have ρ0 : (0 : ℝ) ≤ (1 - Δ) ^ m := pow_nonneg (by linarith) _
  have one : (1 : ℝ) ≤ 1 + (b - 1) * (1 - Δ) ^ m := by
    have := mul_nonneg (by linarith : 0 ≤ b - 1) ρ0; linarith
  have := sum_word K (trials up down) m Δ (fun τ => b ^ (τ.late ∩ U).card)
  change _ = _ at this
  refine this.le.trans ?_
  refine le_trans (sum_le_sum (g := fun c => K.κ c * (1 + (b - 1) * (1 - Δ) ^ m) ^ U.card)
    fun c _ => mul_le_mul_of_nonneg_left ?_ (K.κ_nn c))
    (by rw [← sum_mul, K.κ_sum, one_mul])
  refine (rv_late K m Δ O h0 h1 hb U _ _).trans ?_
  have z : b ^ (({ (RS.init : RS V) with c := c }).late ∩ U).card = 1 := by simp [RS.init]
  rw [z, one_mul]
  refine (Dist.ex_mono ((K.G c).nn_runAll _ _) (g := fun _ => (1 + (b - 1) * (1 - Δ) ^ m) ^ U.card)
    fun r hr => ?_).trans (le_of_eq ?_)
  · have nd := ((K.G c).reading_end (orders_G K O c) r hr).1
    rw [← List.prod_toFinset _ nd, prod_ite_mem, prod_const]
    exact pow_le_pow_right₀ one (card_le_card inter_subset_right)
  · have t : ∀ (l : List (Trial V)) (s : State V), Dist.ex ((K.G c).runAll l s) (fun _ => 1) = 1 := by
      intro l
      induction l with
      | nil => intro s; exact Dist.ex_pure _ _
      | cons e l ih =>
        intro s
        simp only [runAll, Dist.ex_bind, Dist.ex_pure, ih]
        exact (K.G c).ex_run_one s e
    have := Dist.ex_const_mul ((K.G c).runAll (trials up down) ({ (RS.init : RS V) with c := c }).s)
      ((1 + (b - 1) * (1 - Δ) ^ m) ^ U.card) (fun _ => 1)
    rw [t, mul_one] at this
    simpa only [mul_one, RS.init] using this

end Orders

end Combined.Draw
