module

public import RuskeySavage.Ordering.ActivatingSquares

@[expose] public section

/-!
# What a cut imposes on the columns

`I` is an independent set of the free graph. All counts are counts of positions (twice the counts of
columns of the article).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Reserve

open Finset SimpleGraph RuskeySavage Combined.Ranks

noncomputable section

variable {n : ℕ}

open Classical in
/-- Indicator. -/
def chi (P : Prop) : ℝ := if P then 1 else 0

lemma chi_nonneg (P : Prop) : 0 ≤ chi P := by unfold chi; split_ifs <;> norm_num

lemma chi_le_one (P : Prop) : chi P ≤ 1 := by unfold chi; split_ifs <;> norm_num

lemma chi_pos {P : Prop} (h : P) : chi P = 1 := by
  classical
  exact if_pos h

lemma chi_neg {P : Prop} (h : ¬ P) : chi P = 0 := by
  classical
  exact if_neg h

lemma chi_and (P Q : Prop) : chi (P ∧ Q) = chi P * chi Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [chi_pos, chi_neg, hP, hQ]

lemma sum_chi_mul {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    ∑ v, chi (v ∈ s) * f v = ∑ v ∈ s, f v := by
  have : ∀ v, chi (v ∈ s) * f v = if v ∈ s then f v else 0 := fun v => by
    by_cases h : v ∈ s <;> simp [chi_pos, chi_neg, h]
  rw [sum_congr rfl fun v _ => this v, sum_ite_mem, univ_inter]

/-- The setting: a maximal matching and an independent set of the free graph. -/
structure Cut (n : ℕ) where
  M : Finset (Sym2 (V n))
  hM : IsMaximalMatchingOf (Q n) M
  hn : 3 ≤ n
  I : Finset (V n)
  indep : ∀ u v, s(u, v) ∈ freeE M → u ∈ I → v ∉ I

variable (X : Cut n)

/-- `v` is covered. -/
def Cut.cov (v : V n) : Prop := ∃ w, s(v, w) ∈ X.M

open Classical in
/-- The partner of `v` (`v` itself at a hole). -/
def Cut.pt (v : V n) : V n := if h : X.cov v then Classical.choose h else v

lemma Cut.pt_mem {v : V n} (h : X.cov v) : s(v, X.pt v) ∈ X.M := by
  unfold Cut.pt
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma Cut.pt_eq {v w : V n} (h : s(v, w) ∈ X.M) : X.pt v = w :=
  partner_unique X.hM (X.pt_mem ⟨w, h⟩) h

lemma Cut.cov_pt {v : V n} (h : X.cov v) : X.cov (X.pt v) :=
  ⟨v, by rw [Sym2.eq_swap]; exact X.pt_mem h⟩

lemma Cut.pt_pt {v : V n} (h : X.cov v) : X.pt (X.pt v) = v :=
  X.pt_eq (by rw [Sym2.eq_swap]; exact X.pt_mem h)

lemma Cut.pt_invol (v : V n) : X.pt (X.pt v) = v := by
  by_cases h : X.cov v
  · exact X.pt_pt h
  · have : X.pt v = v := by unfold Cut.pt; rw [dif_neg h]
    rw [this, this]

/-- The direction of the partner. -/
lemma Cut.pt_dir {v : V n} (h : X.cov v) : ∃ j, X.pt v = fl j v :=
  adj_dir (X.hM.1.1 _ (X.pt_mem h))

/-- `O'`. -/
def Cut.out (v : V n) : Prop := v ∉ X.I

/-- Covered by `T₀ = M[O']`. -/
def Cut.T0 (v : V n) : Prop := X.out v ∧ X.cov v ∧ X.out (X.pt v)

/-- Covered by `A = M[I]`. -/
def Cut.Ap (v : V n) : Prop := v ∈ X.I ∧ X.cov v ∧ X.pt v ∈ X.I

/-- The pair of `v` is in the direction `i`. -/
def Cut.par (i : Fin n) (v : V n) : Prop := X.cov v ∧ X.pt v = fl i v

def Cut.Qc (i : Fin n) (v : V n) : Prop :=
  X.T0 v ∧ ¬ X.par i v ∧ X.out (fl i v) ∧ X.out (fl i (X.pt v))

def Cut.Rc (i : Fin n) (v : V n) : Prop :=
  X.Ap v ∧ ¬ X.par i v ∧
    ¬ (s(fl i v, fl i (X.pt v)) ∈ X.M ∧ X.out (fl i v) ∧ X.out (fl i (X.pt v)))

def Cut.lc (i : Fin n) (v : V n) : Prop := X.out v ∧ X.out (fl i v) ∧ ¬ X.T0 v

/-- Number of positions. -/
def cnt (P : V n → Prop) : ℝ := ∑ v, chi (P v)

lemma cnt_nonneg (P : V n → Prop) : 0 ≤ cnt P := sum_nonneg fun _ _ => chi_nonneg _

lemma cnt_split {P Q R : V n → Prop} (h : ∀ v, P v ↔ Q v ∨ R v) (hd : ∀ v, Q v → ¬ R v) :
    cnt P = cnt Q + cnt R := by
  unfold cnt
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases hq : Q v
  · rw [chi_pos ((h v).2 (Or.inl hq)), chi_pos hq, chi_neg (hd v hq), add_zero]
  · by_cases hr : R v
    · rw [chi_pos ((h v).2 (Or.inr hr)), chi_neg hq, chi_pos hr, zero_add]
    · rw [chi_neg (fun hp => ((h v).1 hp).elim hq hr), chi_neg hq, chi_neg hr, add_zero]

lemma cnt_congr {P Q : V n → Prop} (h : ∀ v, P v ↔ Q v) : cnt P = cnt Q := by
  rw [show P = Q from funext fun v => propext (h v)]

/-- Reindexing by an involution. -/
lemma cnt_invol (σ : V n → V n) (hσ : ∀ v, σ (σ v) = v) (P : V n → Prop) :
    cnt (fun v => P (σ v)) = cnt P :=
  Equiv.sum_comp (Function.Involutive.toPerm σ hσ) fun v => chi (P v)

lemma cnt_mono {P Q : V n → Prop} (h : ∀ v, P v → Q v) : cnt P ≤ cnt Q := by
  refine sum_le_sum fun v _ => ?_
  by_cases h1 : P v
  · rw [chi_pos h1, chi_pos (h v h1)]
  · rw [chi_neg h1]; exact chi_nonneg _

/-- `λ = b(V)/2 - b(I)`. -/
def Cut.lam : ℝ := (∑ v, (bdem X.M v : ℝ)) / 2 - ∑ v ∈ X.I, (bdem X.M v : ℝ)

/-- `D_i`. -/
def Cut.Dd (i : Fin n) : ℝ := (cnt (X.Qc i) + cnt (X.Rc i)) / 2 + cnt (X.lc i)

lemma Cut.Dd_nonneg (i : Fin n) : 0 ≤ X.Dd i := by
  have h1 := cnt_nonneg (X.Qc i)
  have h2 := cnt_nonneg (X.Rc i)
  have h3 := cnt_nonneg (X.lc i)
  unfold Cut.Dd; linarith

lemma Cut.bdem_eq (v : V n) : (bdem X.M v : ℝ) = 2 - chi (X.cov v) := by
  have h1 := X.hM.1.2 v
  unfold bdem
  by_cases h : X.cov v
  · rw [chi_pos h]
    obtain ⟨w, hw⟩ := h
    have h2 := CubeParity.deg_pos_of hw (Sym2.mem_mk_left v w)
    have : 2 - deg X.M v = 1 := by omega
    rw [this]; norm_num
  · rw [chi_neg h]
    have : deg X.M v = 0 := by
      rw [deg_eq_zero_iff]
      intro e he hv
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
      exact h ⟨w, he⟩
    rw [this]; norm_num

/-- `λ = N - 2 |I| + a - t₀`. -/
lemma Cut.lam_eq :
    X.lam = (cnt (fun _ : V n => True) - 2 * cnt (· ∈ X.I)) + (cnt X.Ap - cnt X.T0) / 2 := by
  classical
  have h1 : (∑ v, (bdem X.M v : ℝ)) = 2 * cnt (fun _ : V n => True) - cnt X.cov := by
    unfold cnt
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by rw [X.bdem_eq, chi_pos trivial, mul_one]
  have h2 : (∑ v ∈ X.I, (bdem X.M v : ℝ))
      = 2 * cnt (· ∈ X.I) - cnt (fun v => v ∈ X.I ∧ X.cov v) := by
    unfold cnt
    rw [← sum_chi_mul X.I, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [X.bdem_eq, chi_and]
    by_cases h : v ∈ X.I <;> simp [chi_pos, chi_neg, h] <;> ring
  -- crossing pairs, seen from each end
  set cI := fun v => v ∈ X.I ∧ X.cov v ∧ X.out (X.pt v) with hcI
  set cO := fun v => X.out v ∧ X.cov v ∧ X.pt v ∈ X.I with hcO
  have h3 : cnt cI = cnt cO := by
    rw [← cnt_invol X.pt X.pt_invol cO]
    refine cnt_congr fun v => ?_
    simp only [hcI, hcO, Cut.out]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, X.cov_pt h2, by rwa [X.pt_pt h2]⟩
    · rintro ⟨h1, h2, h3⟩
      have hv : X.cov v := by
        have : X.cov (X.pt (X.pt v)) := X.cov_pt h2
        rwa [X.pt_invol] at this
      rw [X.pt_pt hv] at h3
      exact ⟨h3, hv, h1⟩
  have h4 : cnt X.cov = cnt X.T0 + cnt X.Ap + cnt cI + cnt cO := by
    rw [cnt_split (P := X.cov) (Q := fun v => X.T0 v ∨ X.Ap v) (R := fun v => cI v ∨ cO v),
      cnt_split (P := fun v => X.T0 v ∨ X.Ap v) (Q := X.T0) (R := X.Ap) (fun _ => Iff.rfl),
      cnt_split (P := fun v => cI v ∨ cO v) (Q := cI) (R := cO) (fun _ => Iff.rfl)]
    · ring
    all_goals
      intro v
      simp only [hcI, hcO, Cut.T0, Cut.Ap, Cut.out]
      by_cases h1 : v ∈ X.I <;> by_cases h2 : X.cov v <;> by_cases h3 : X.pt v ∈ X.I <;>
        simp [h1, h2, h3]
  have h5 : cnt (fun v => v ∈ X.I ∧ X.cov v) = cnt X.Ap + cnt cI := by
    refine cnt_split (fun v => ?_) (fun v => ?_)
    all_goals
      simp only [hcI, Cut.Ap, Cut.out]
      by_cases h1 : v ∈ X.I <;> by_cases h2 : X.cov v <;> by_cases h3 : X.pt v ∈ X.I <;>
        simp [h1, h2, h3]
  unfold Cut.lam
  rw [h1, h2, h5, h4, h3]
  ring

/-- Both ends of a vertical pair inside `I` are paired. -/
lemma Cut.par_of_both_in (i : Fin n) (v : V n) (h1 : v ∈ X.I) (h2 : fl i v ∈ X.I) :
    X.Ap v ∧ X.par i v := by
  have hm : s(v, fl i v) ∈ X.M := by
    by_contra h
    exact X.indep v (fl i v) (mem_freeE_dir.2 h) h1 h2
  have hpt := X.pt_eq hm
  exact ⟨⟨h1, ⟨_, hm⟩, hpt ▸ h2⟩, ⟨_, hm⟩, hpt⟩

/-- `N - 2 |I| = 2 (|X_i| - a_i)`. -/
lemma Cut.cols (i : Fin n) :
    cnt (fun _ : V n => True) - 2 * cnt (· ∈ X.I) =
      cnt (fun v => X.out v ∧ X.out (fl i v)) - cnt (fun v => X.Ap v ∧ X.par i v) := by
  classical
  have h1 : cnt (fun v => X.Ap v ∧ X.par i v) = cnt (fun v => v ∈ X.I ∧ fl i v ∈ X.I) := by
    refine cnt_congr fun v => ⟨fun ⟨ha, _, hp⟩ => ⟨ha.1, hp ▸ ha.2.2⟩,
      fun ⟨h1, h2⟩ => X.par_of_both_in i v h1 h2⟩
  have h2 := cnt_invol (fl i) (fl_fl i) (· ∈ X.I)
  have h3 : cnt (fun _ : V n => True) + cnt (fun v => v ∈ X.I ∧ fl i v ∈ X.I)
      = cnt (fun v => X.out v ∧ X.out (fl i v)) + (cnt (· ∈ X.I) + cnt (fun v => fl i v ∈ X.I)) := by
    unfold cnt
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    unfold Cut.out
    by_cases a : v ∈ X.I <;> by_cases b : fl i v ∈ X.I <;> simp [chi_pos, chi_neg, a, b]
  rw [h1]
  linarith

/-- The main count: `λ = t_i - a_i + D_i`. -/
lemma Cut.lam_col (i : Fin n) :
    X.lam = cnt (fun v => X.T0 v ∧ X.par i v) / 2 - cnt (fun v => X.Ap v ∧ X.par i v) / 2
      + X.Dd i := by
  set C1 := fun v => X.T0 v ∧ ¬ X.par i v ∧ X.out (fl i v) ∧ ¬ X.out (fl i (X.pt v)) with hC1
  set C2 := fun v => X.T0 v ∧ ¬ X.par i v ∧ ¬ X.out (fl i v) ∧ X.out (fl i (X.pt v)) with hC2
  set Mm := fun v => X.T0 v ∧ ¬ X.par i v ∧ ¬ X.out (fl i v) ∧ ¬ X.out (fl i (X.pt v)) with hMm
  have hpar_out : ∀ v, X.T0 v → X.par i v → X.out (fl i v) := fun v h p => p.2 ▸ h.2.2
  have h1 : cnt (fun v => X.out v ∧ X.out (fl i v))
      = cnt (fun v => X.T0 v ∧ X.par i v) + cnt (X.Qc i) + cnt C1 + cnt (X.lc i) := by
    rw [cnt_split (P := fun v => X.out v ∧ X.out (fl i v))
        (Q := fun v => (X.T0 v ∧ X.par i v ∨ X.Qc i v) ∨ C1 v) (R := X.lc i),
      cnt_split (P := fun v => (X.T0 v ∧ X.par i v ∨ X.Qc i v) ∨ C1 v)
        (Q := fun v => X.T0 v ∧ X.par i v ∨ X.Qc i v) (R := C1) (fun _ => Iff.rfl),
      cnt_split (P := fun v => X.T0 v ∧ X.par i v ∨ X.Qc i v)
        (Q := fun v => X.T0 v ∧ X.par i v) (R := X.Qc i) (fun _ => Iff.rfl)]
    · exact fun v h h' => h'.2.1 h.2
    · intro v h h'
      rcases h with h | h
      · exact h'.2.1 h.2
      · exact h'.2.2.2 h.2.2.2
    · intro v
      have hp := hpar_out v
      have ho : X.T0 v → X.out v := fun h => h.1
      simp only [hC1, Cut.Qc, Cut.lc]
      tauto
    · intro v h h'
      rcases h with (h | h) | h
      · exact h'.2.2 h.1
      · exact h'.2.2 h.1
      · exact h'.2.2 h.1
  have h2 : cnt X.T0 = cnt (fun v => X.T0 v ∧ X.par i v) + cnt (X.Qc i) + cnt C1 + cnt C2
      + cnt Mm := by
    rw [cnt_split (P := X.T0)
        (Q := fun v => ((X.T0 v ∧ X.par i v ∨ X.Qc i v) ∨ C1 v) ∨ C2 v) (R := Mm),
      cnt_split (P := fun v => ((X.T0 v ∧ X.par i v ∨ X.Qc i v) ∨ C1 v) ∨ C2 v)
        (Q := fun v => (X.T0 v ∧ X.par i v ∨ X.Qc i v) ∨ C1 v) (R := C2) (fun _ => Iff.rfl),
      cnt_split (P := fun v => (X.T0 v ∧ X.par i v ∨ X.Qc i v) ∨ C1 v)
        (Q := fun v => X.T0 v ∧ X.par i v ∨ X.Qc i v) (R := C1) (fun _ => Iff.rfl),
      cnt_split (P := fun v => X.T0 v ∧ X.par i v ∨ X.Qc i v)
        (Q := fun v => X.T0 v ∧ X.par i v) (R := X.Qc i) (fun _ => Iff.rfl)]
    · exact fun v h h' => h'.2.1 h.2
    · intro v h h'
      rcases h with h | h
      · exact h'.2.1 h.2
      · exact h'.2.2.2 h.2.2.2
    · intro v h h'
      rcases h with (h | h) | h
      · exact h'.2.1 h.2
      · exact h'.2.2.1 h.2.2.1
      · exact h'.2.2.1 h.2.2.1
    · intro v
      simp only [hC1, hC2, hMm, Cut.Qc]
      tauto
    · intro v h h'
      simp only [hC1, hC2, hMm, Cut.Qc] at h h'
      tauto
  have h3 : cnt C1 = cnt C2 := by
    rw [← cnt_invol X.pt X.pt_invol C2]
    have key : ∀ v, X.T0 v → X.T0 (X.pt v) ∧ (X.par i (X.pt v) ↔ X.par i v) := by
      intro v h
      refine ⟨⟨h.2.2, X.cov_pt h.2.1, by rw [X.pt_pt h.2.1]; exact h.1⟩, ?_⟩
      unfold Cut.par
      rw [X.pt_pt h.2.1]
      constructor
      · intro hp
        refine ⟨h.2.1, ?_⟩
        conv_rhs => rw [hp.2]
        rw [fl_fl]
      · intro hp
        refine ⟨X.cov_pt h.2.1, ?_⟩
        rw [hp.2, fl_fl]
    refine cnt_congr fun v => ?_
    constructor
    · intro h
      obtain ⟨k1, k2⟩ := key v h.1
      refine ⟨k1, fun hp => h.2.1 (k2.1 hp), h.2.2.2, ?_⟩
      rw [X.pt_pt h.1.2.1]; exact h.2.2.1
    · intro h
      obtain ⟨k1, k2⟩ := key _ h.1
      rw [X.pt_invol] at k1 k2
      have hv := k1.2.1
      refine ⟨k1, fun hp => h.2.1 (k2.1 hp), ?_, h.2.2.1⟩
      have := h.2.2.2
      rwa [X.pt_pt hv] at this
  -- translation: pairs of `T₀` between mixed columns are the successfully translated pairs of `A`
  have h4 : cnt Mm + cnt (X.Rc i) + cnt (fun v => X.Ap v ∧ X.par i v) = cnt X.Ap := by
    set Tr := fun v => X.Ap v ∧ ¬ X.par i v ∧
      (s(fl i v, fl i (X.pt v)) ∈ X.M ∧ X.out (fl i v) ∧ X.out (fl i (X.pt v))) with hTr
    have e1 : cnt Mm = cnt Tr := by
      rw [← cnt_invol (fl i) (fl_fl i) Tr]
      refine cnt_congr fun v => ?_
      constructor
      · rintro ⟨⟨ho, hc, hop⟩, hnp, a1, a2⟩
        have a1' : fl i v ∈ X.I := not_not.1 a1
        have a2' : fl i (X.pt v) ∈ X.I := not_not.1 a2
        have hm : s(fl i v, fl i (X.pt v)) ∈ X.M := by
          by_contra h
          have hadj : (Q n).Adj (fl i v) (fl i (X.pt v)) := by
            obtain ⟨j, hj⟩ := X.pt_dir hc
            rw [hj, fl_comm]
            exact adj_fl _ _
          exact X.indep _ _ (mem_freeE.2 ⟨hadj, h⟩) a1' a2'
        have hpt := X.pt_eq hm
        have hne : ¬ X.par i (fl i v) := by
          intro p
          have := p.2
          rw [hpt, fl_fl] at this
          refine hnp ⟨hc, ?_⟩
          conv_rhs => rw [← this]
          rw [fl_fl]
        refine ⟨⟨a1', ⟨_, hm⟩, hpt ▸ a2'⟩, hne, ?_⟩
        rw [hpt, fl_fl, fl_fl]
        exact ⟨X.pt_mem hc, ho, hop⟩
      · rintro ⟨⟨hi, hc, hip⟩, hnp, hm, ho, hop⟩
        rw [fl_fl] at hm ho
        have hpt := X.pt_eq hm
        refine ⟨⟨ho, ⟨_, hm⟩, hpt ▸ hop⟩, ?_, not_not_intro hi, ?_⟩
        · intro p
          have := p.2
          rw [hpt] at this
          have h' := congrArg (fl i) this
          rw [fl_fl, fl_fl] at h'
          exact hnp ⟨hc, by rw [fl_fl]; exact h'⟩
        · rw [hpt, fl_fl]; exact not_not_intro hip
    rw [e1, ← cnt_split (P := fun v => X.Ap v ∧ ¬ X.par i v) (Q := Tr) (R := X.Rc i),
      ← cnt_split (P := X.Ap) (Q := fun v => X.Ap v ∧ ¬ X.par i v)
        (R := fun v => X.Ap v ∧ X.par i v)]
    · intro v; tauto
    · exact fun v h h' => h.2 h'.2
    · intro v
      simp only [hTr, Cut.Rc]
      tauto
    · exact fun v h h' => h'.2.2 h.2.2
  have h5 := X.lam_eq
  have h6 := X.cols i
  unfold Cut.Dd
  linarith

/-- `∑ D_i ≤ 2 n λ`. -/
lemma Cut.sum_Dd : ∑ i, X.Dd i ≤ 2 * n * X.lam := by
  classical
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast X.hn
  -- each covered position has exactly one direction
  have one : ∀ (P : V n → Prop), (∀ v, P v → X.cov v) →
      ∑ i, cnt (fun v => P v ∧ X.par i v) = cnt P := by
    intro P hP
    unfold cnt
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : P v
    · obtain ⟨j, hj⟩ := X.pt_dir (hP v h)
      rw [sum_eq_single j]
      · rw [chi_pos h, chi_pos]
        exact ⟨h, hP v h, hj⟩
      · intro i _ hi
        exact chi_neg fun ⟨_, _, hi'⟩ => hi (fl_dir_inj (hi'.symm.trans hj))
      · simp
    · rw [chi_neg h]
      exact sum_eq_zero fun i _ => chi_neg fun h' => h h'.1
  have eT := one X.T0 fun v h => h.2.1
  have eA := one X.Ap fun v h => h.2.1
  have e1 : (n : ℝ) * X.lam = cnt X.T0 / 2 - cnt X.Ap / 2 + ∑ i, X.Dd i := by
    have : ∑ _i : Fin n, X.lam = ∑ i, (cnt (fun v => X.T0 v ∧ X.par i v) / 2
        - cnt (fun v => X.Ap v ∧ X.par i v) / 2 + X.Dd i) :=
      sum_congr rfl fun i _ => X.lam_col i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib, sum_sub_distrib,
      ← sum_div, ← sum_div, eT, eA] at this
    exact this
  -- successful translations
  have e2 : ∀ i, cnt X.Ap - cnt (fun v => X.Ap v ∧ X.par i v) - cnt (X.Rc i)
      ≤ cnt X.T0 - cnt (fun v => X.T0 v ∧ X.par i v) := by
    intro i
    set Tr := fun v => X.Ap v ∧ ¬ X.par i v ∧
      (s(fl i v, fl i (X.pt v)) ∈ X.M ∧ X.out (fl i v) ∧ X.out (fl i (X.pt v))) with hTr
    have a1 : cnt X.Ap = cnt Tr + cnt (X.Rc i) + cnt (fun v => X.Ap v ∧ X.par i v) := by
      rw [← cnt_split (P := fun v => X.Ap v ∧ ¬ X.par i v) (Q := Tr) (R := X.Rc i),
        ← cnt_split (P := X.Ap) (Q := fun v => X.Ap v ∧ ¬ X.par i v)
          (R := fun v => X.Ap v ∧ X.par i v)]
      · intro v; tauto
      · exact fun v h h' => h.2 h'.2
      · intro v
        simp only [hTr, Cut.Rc]
        tauto
      · exact fun v h h' => h'.2.2 h.2.2
    have a2 : cnt Tr ≤ cnt (fun v => X.T0 v ∧ ¬ X.par i v) := by
      rw [← cnt_invol (fl i) (fl_fl i) (fun v => X.T0 v ∧ ¬ X.par i v)]
      refine cnt_mono fun v h => ?_
      obtain ⟨⟨_, hc, _⟩, hnp, hm, ho, hop⟩ := h
      have hpt := X.pt_eq hm
      refine ⟨⟨ho, ⟨_, hm⟩, hpt ▸ hop⟩, fun p => ?_⟩
      have := p.2
      rw [hpt, fl_fl] at this
      have h' := congrArg (fl i) this
      rw [fl_fl] at h'
      exact hnp ⟨hc, h'⟩
    have a3 : cnt X.T0 = cnt (fun v => X.T0 v ∧ ¬ X.par i v)
        + cnt (fun v => X.T0 v ∧ X.par i v) :=
      cnt_split (fun v => by tauto) (fun v h h' => h.2 h'.2)
    linarith
  have e3 := sum_le_sum (s := univ) fun i _ => e2 i
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, eT, eA] at e3
  have e4 : ∑ i, cnt (X.Rc i) ≤ 2 * ∑ i, X.Dd i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h1 := cnt_nonneg (X.Qc i)
    have h2 := cnt_nonneg (X.lc i)
    unfold Cut.Dd; linarith
  have e5 : 0 ≤ ∑ i, X.Dd i := sum_nonneg fun i _ => X.Dd_nonneg i
  set D := ∑ i, X.Dd i
  set a := cnt X.Ap
  set t := cnt X.T0
  have e6 : ((n : ℝ) - 1) * (a - t) ≤ 2 * D := by linarith
  have e7 : ((n : ℝ) - 2) * D ≤ (n - 1) * (n * X.lam) := by
    have : ((n : ℝ) - 1) * D = (n - 1) * (n * X.lam) + (n - 1) * (a - t) / 2 := by
      rw [e1]; ring
    linarith
  have e8 : 0 ≤ X.lam := by
    by_contra h
    have h' : ((n : ℝ) - 1) * (n * X.lam) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg (by linarith) (not_le.1 h))
    have := mul_nonneg (show (0 : ℝ) ≤ n - 2 by linarith) e5
    linarith
  have e9 : ((n : ℝ) - 1) * (n * X.lam) ≤ (n - 2) * (2 * n * X.lam) := by
    have : 0 ≤ ((n : ℝ) - 3) * (n * X.lam) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) e8)
    linarith
  exact le_of_mul_le_mul_left (e7.trans e9) (by linarith)

lemma Cut.lam_nonneg : 0 ≤ X.lam := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast X.hn
  have h1 := X.sum_Dd
  have h2 : 0 ≤ ∑ i, X.Dd i := sum_nonneg fun i _ => X.Dd_nonneg i
  by_contra h
  have : 2 * (n : ℝ) * X.lam < 0 := mul_neg_of_pos_of_neg (by linarith) (not_le.1 h)
  linarith

end

end Combined.Reserve
