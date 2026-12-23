module

public import RuskeySavage.Selection.TreeReading
public import RuskeySavage.Selection.Announcements

@[expose] public section

/-!
# A reading as a word (positions of the interval law)

* A *chain* is a word `Fin L → A` whose letter at `t` is drawn with a kernel depending on a state read from the
  strict past: `cprob`, its prefix marginals (`sum_prefix`) and the expectation of the final state (`cex`).
* The *reading chain* of a family of rooted forests: position 0 is passive and draws a certificate, which
  fixes the forest; then each trial takes `m` early positions, where its outcome is revealed with probability
  `Δ` if it is not yet known, and one late position.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset

/-! ## Chains -/

section Chain

variable {A S : Type*} [Fintype A] [DecidableEq A]
variable (k : ℕ → S → A → ℝ) (up : ℕ → S → A → S) {L : ℕ}

/-- The state before position `t`. -/
def cst (s0 : S) (w : Fin L → A) : ℕ → S
  | 0 => s0
  | t + 1 => if h : t < L then up t (cst s0 w t) (w ⟨t, h⟩) else cst s0 w t

/-- The probability of a word. -/
noncomputable def cprob (s0 : S) (w : Fin L → A) : ℝ := ∏ t : Fin L, k t (cst up s0 w t) (w t)

/-- The probability of the first `m` letters. -/
noncomputable def cpre (s0 : S) (w : Fin L → A) (m : ℕ) : ℝ :=
  ∏ t ∈ univ.filter (fun t : Fin L => t.val < m), k t (cst up s0 w t) (w t)

lemma cst_succ (s0 : S) (w : Fin L → A) (t : Fin L) :
    cst up s0 w (t.val + 1) = up t (cst up s0 w t) (w t) := by
  rw [cst, dif_pos t.isLt]

lemma cst_congr (s0 : S) {w w' : Fin L → A} {t : ℕ} (h : ∀ i : Fin L, i.val < t → w i = w' i) :
    cst up s0 w t = cst up s0 w' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := ih fun i hi => h i (by omega)
    simp only [cst]
    split_ifs with c
    · rw [e, h ⟨t, c⟩ (by simp)]
    · exact e

lemma cpre_congr (s0 : S) {w w' : Fin L → A} {m : ℕ} (h : ∀ i : Fin L, i.val < m → w i = w' i) :
    cpre k up s0 w m = cpre k up s0 w' m := by
  refine prod_congr rfl fun t ht => ?_
  have c := (mem_filter.1 ht).2
  rw [cst_congr up s0 (w := w) (w' := w') fun i hi => h i (by omega), h t c]

lemma cpre_succ (s0 : S) (w : Fin L → A) (t : Fin L) :
    cpre k up s0 w (t.val + 1) = cpre k up s0 w t.val * k t (cst up s0 w t) (w t) := by
  unfold cpre
  have : (univ.filter fun i : Fin L => i.val < t.val + 1) =
      insert t (univ.filter fun i : Fin L => i.val < t.val) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [this, prod_insert (by simp), mul_comm]

lemma cpre_all (s0 : S) (w : Fin L → A) : cpre k up s0 w L = cprob k up s0 w := by
  unfold cpre cprob
  rw [filter_true_of_mem fun t _ => t.isLt]

lemma cprob_nonneg (hk : ∀ t s a, 0 ≤ k t s a) (s0 : S) (w : Fin L → A) : 0 ≤ cprob k up s0 w :=
  prod_nonneg fun _ _ => hk _ _ _

/-- The marginal on the first `m` letters. -/
theorem sum_prefix (h1 : ∀ t s, ∑ a, k t s a = 1) (s0 : S) {m : ℕ} (hm : m ≤ L) (w : Fin L → A) :
    ∑ w' : Fin L → A, (if ∀ i : Fin L, i.val < m → w' i = w i then cprob k up s0 w' else 0) =
      cpre k up s0 w m := by
  induction hd : L - m generalizing m w with
  | zero =>
    have mL : m = L := by omega
    subst mL
    have e : ∀ w' : Fin m → A, (∀ i : Fin m, i.val < m → w' i = w i) ↔ w' = w := fun w' =>
      ⟨fun h => funext fun i => h i i.isLt, fun h i _ => by rw [h]⟩
    simp only [e]
    rw [sum_ite_eq' univ w, if_pos (mem_univ _), cpre_all]
  | succ d ih =>
    have mL : m < L := by omega
    set t : Fin L := ⟨m, mL⟩ with ht
    have split : ∀ w' : Fin L → A,
        (if ∀ i : Fin L, i.val < m → w' i = w i then cprob k up s0 w' else 0) =
          ∑ a, (if ∀ i : Fin L, i.val < m + 1 → w' i = Function.update w t a i
            then cprob k up s0 w' else 0) := by
      intro w'
      have iff : ∀ a, (∀ i : Fin L, i.val < m + 1 → w' i = Function.update w t a i) ↔
          (a = w' t ∧ ∀ i : Fin L, i.val < m → w' i = w i) := by
        intro a
        constructor
        · intro h
          refine ⟨?_, fun i hi => ?_⟩
          · have := h t (by simp [ht])
            simpa using this.symm
          · have := h i (by omega)
            rwa [Function.update_of_ne (fun c => by rw [c, ht] at hi; exact lt_irrefl _ hi)] at this
        · rintro ⟨rfl, h⟩ i hi
          by_cases c : i = t
          · subst c; simp
          · rw [Function.update_of_ne c]
            refine h i ?_
            have : i.val ≠ m := fun q => c (Fin.ext q)
            omega
      simp only [iff, ite_and]
      rw [sum_ite_eq' univ (w' t), if_pos (mem_univ _)]
    rw [sum_congr rfl fun w' _ => split w', sum_comm]
    have step : ∀ a, ∑ w' : Fin L → A,
          (if ∀ i : Fin L, i.val < m + 1 → w' i = Function.update w t a i
            then cprob k up s0 w' else 0) = cpre k up s0 w m * k m (cst up s0 w m) a := by
      intro a
      rw [ih (m := m + 1) (by omega) (Function.update w t a) (by omega)]
      have ag : ∀ i : Fin L, i.val < m → Function.update w t a i = w i := fun i hi =>
        Function.update_of_ne (fun c => by rw [c, ht] at hi; exact lt_irrefl _ hi) _ _
      have := cpre_succ k up s0 (Function.update w t a) t
      change cpre k up s0 (Function.update w t a) (m + 1) =
        cpre k up s0 (Function.update w t a) m * k m (cst up s0 (Function.update w t a) m)
          (Function.update w t a t) at this
      rw [this, cpre_congr k up s0 ag, cst_congr up s0 ag, Function.update_self]
    rw [sum_congr rfl fun a _ => step a, ← mul_sum, h1, mul_one]

lemma cprob_sum (h1 : ∀ t s, ∑ a, k t s a = 1) (s0 : S) [Nonempty A] :
    ∑ w : Fin L → A, cprob k up s0 w = 1 := by
  have := sum_prefix k up h1 s0 (m := 0) (Nat.zero_le L) (fun _ => Classical.arbitrary A)
  simpa [cpre] using this

/-- Expectation of a function of the state after `n` letters from position `t`. -/
noncomputable def cex (g : S → ℝ) : ℕ → ℕ → S → ℝ
  | 0, _, s => g s
  | n + 1, t, s => ∑ a, k t s a * cex g n (t + 1) (up t s a)

lemma cex_shift (g : S → ℝ) (n : ℕ) : ∀ t s,
    cex k up g n (t + 1) s = cex (fun i => k (i + 1)) (fun i => up (i + 1)) g n t s := by
  induction n with
  | zero => intro t s; rfl
  | succ n ih =>
    intro t s
    exact sum_congr rfl fun a _ => by rw [ih]

lemma cst_cons (s0 : S) (a : A) (w : Fin L → A) (t : ℕ) :
    cst up s0 (Fin.cons a w : Fin (L + 1) → A) (t + 1) =
      cst (fun i => up (i + 1)) (up 0 s0 a) w t := by
  induction t with
  | zero =>
    exact cst_succ up s0 (Fin.cons a w : Fin (L + 1) → A) 0
  | succ t ih =>
    rw [cst, ih]
    conv_rhs => rw [cst]
    by_cases c : t < L
    · rw [dif_pos (Nat.succ_lt_succ c), dif_pos c]
      rfl
    · rw [dif_neg (fun q => c (Nat.lt_of_succ_lt_succ q)), dif_neg c]

theorem sum_cprob (g : S → ℝ) : ∀ (L : ℕ) (k : ℕ → S → A → ℝ) (up : ℕ → S → A → S) (s0 : S),
    ∑ w : Fin L → A, cprob k up s0 w * g (cst up s0 w L) = cex k up g L 0 s0 := by
  intro L
  induction L with
  | zero =>
    intro k up s0
    simp [cprob, cex, cst]
  | succ L ih =>
    intro k up s0
    rw [← (Fin.consEquiv fun _ : Fin (L + 1) => A).sum_comp, Fintype.sum_prod_type]
    change ∑ a, ∑ w : Fin L → A, cprob k up s0 (Fin.cons a w : Fin (L + 1) → A) *
      g (cst up s0 (Fin.cons a w : Fin (L + 1) → A) (L + 1)) = ∑ a, k 0 s0 a * cex k up g L (0 + 1) (up 0 s0 a)
    refine sum_congr rfl fun a _ => ?_
    rw [cex_shift, ← ih, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    have e : cprob k up s0 (Fin.cons a w : Fin (L + 1) → A) =
        k 0 s0 a * cprob (fun i => k (i + 1)) (fun i => up (i + 1)) (up 0 s0 a) w := by
      unfold cprob
      rw [Fin.prod_univ_succ]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      rw [Fin.val_succ, cst_cons, Fin.cons_succ]
    rw [e, cst_cons, mul_assoc]

end Chain

end Combined.Draw
