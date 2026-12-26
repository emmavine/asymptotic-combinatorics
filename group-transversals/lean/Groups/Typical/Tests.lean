module

public import Groups.Typical.Draw

/-!
# The tests

Each count of the lemma on the random sets is one test: its trials use different variables.
-/

@[expose] public section

namespace Groups.Typ

open Finset ClosingProof
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The weight of a set of values for a cell. -/
noncomputable def cw (p : ℝ) (B : Finset (Fin 6)) : ℝ := ∑ a ∈ B, (![1 - p, p / 4, p / 4, p / 4, p / 4, 0] : Fin 6 → ℝ) a

/-- The weight of a set of values for a name of the kind `k`. -/
noncomputable def kw (t p : ℝ) (k : Fin 3) (B : Finset (Fin 6)) : ℝ :=
  ∑ a ∈ B, (if k = 2 then ![1 - p, 0, p / 3, p / 3, 0, p / 3] else
    ![1 - t - (t + p), t, (t + p) / 4, (t + p) / 4, (t + p) / 4, (t + p) / 4] : Fin 6 → ℝ) a

section
variable {E : Finset M.Cell} {U : ι → Finset M.Nam} {t p : ℝ} (t0 : 0 ≤ t) (p0 : 0 ≤ p) (h2 : 2 * t + p ≤ 1)

theorem base_cell (e : M.Cell) (B : Finset (Fin 6)) : ∑ a ∈ B, base (ι := ι) t p (.inl e) a = cw p B := rfl
theorem base_name (i : ι) (v : M.Nam) (B : Finset (Fin 6)) : ∑ a ∈ B, base t p (.inr (i, v) : Var M ι) a = kw t p v.1 B := rfl

include t0 p0 h2

theorem base_nonneg (k : Var M ι) (a : Fin 6) : 0 ≤ base t p k a := by
  rcases k with e | ⟨i, v⟩
  · fin_cases a <;> simp [base] <;> linarith
  · simp only [base]
    split_ifs <;> fin_cases a <;> simp <;> linarith

theorem base_le (k : Var M ι) (B : Finset (Fin 6)) : ∑ a ∈ B, base t p k a ≤ 1 := by
  have one : ∑ a, base t p k a = 1 := by
    rcases k with e | ⟨i, v⟩
    · simp [base, Fin.sum_univ_six]; ring
    · simp only [base]
      split_ifs <;> simp [Fin.sum_univ_six] <;> ring
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun a _ _ => base_nonneg t0 p0 h2 k a).trans_eq one

/-- The probability space. -/
@[reducible] noncomputable def spc (E : Finset M.Cell) (U : ι → Finset M.Nam) : FinProd :=
  space (law E U t p) (law_nonneg t0 p0 h2) law_sum

/-- One test with `n` trials. -/
theorem test {μ : Type*} {d : ℕ} (T : Finset μ) (c : μ → Fin d → Var M ι) (B : Fin d → Finset (Fin 6)) (w : Fin d → ℝ)
    (inj : ∀ m ∈ T, ∀ m' ∈ T, ∀ j j', c m j = c m' j' → m = m' ∧ j = j') (hT : T.card = M.n) (hn : 0 < M.n) (hd : 0 < d)
    (hd3 : d ≤ 3) (hB : ∀ j, (0 : Fin 6) ∉ B j) (hw : ∀ m ∈ T, ∀ j, ∑ a ∈ B j, base t p (c m j) a = w j) {b : ℝ}
    (hb : ((T.filter fun m => ¬∀ j, Adm E U (c m j)).card : ℝ) ≤ b) {x : ℝ} (hx : 0 < x) :
    fail (spc t0 p0 h2 E U) (fun ω => |((T.filter fun m => ∀ j, ω (c m j) ∈ B j).card : ℝ) - M.n * ∏ j, w j| ≤ b + x) ≤
      2 * Real.exp (-2 * x ^ 2 / (3 * M.n)) := by
  have hTn : T.Nonempty := card_pos.1 (hT ▸ hn)
  obtain ⟨m₀, hm₀⟩ := hTn
  have w0 : ∀ j, 0 ≤ w j := fun j => by rw [← hw m₀ hm₀ j]; exact sum_nonneg fun a _ => base_nonneg t0 p0 h2 _ a
  have w1 : ∀ j, w j ≤ 1 := fun j => by rw [← hw m₀ hm₀ j]; exact base_le t0 p0 h2 _ _
  have W0 : 0 ≤ ∏ j, w j := prod_nonneg fun j _ => w0 j
  have W1 : ∏ j, w j ≤ 1 := prod_le_one₀ (fun j _ => w0 j) fun j _ => w1 j
  have b0 : 0 ≤ b := (Nat.cast_nonneg _).trans hb
  have n0 : (0 : ℝ) < M.n := by exact_mod_cast hn
  have conc := count_conc (h0 := law_nonneg (E := E) (U := U) t0 p0 h2) (h1 := law_sum) T c B inj ⟨m₀, hm₀⟩ hd hx
  have mean := mean_close W0 (fun m => ∀ j, Adm E U (c m j)) (T := T)
    (f := fun m => ∏ j, ∑ a ∈ B j, law E U t p (c m j) a) (fun m hm g => prod_congr rfl fun j _ => by
      rw [law_set (hB j), if_pos (g j), hw m hm j]) (fun m hm g => by
      obtain ⟨j, hj⟩ := not_forall.1 g
      exact prod_eq_zero (mem_univ j) (by rw [law_set (hB j), if_neg hj])) (b := b) (by convert hb)
  refine (fail_mono fun ω h => ?_).trans (conc.trans ?_)
  · rw [hT] at mean
    refine (abs_sub_le _ _ _).trans (add_comm b x ▸ add_le_add h (mean.trans (mul_le_of_le_one_right b0 W1)))
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff, hT]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd3) n0.le

variable {K : ℕ} (S : Setting M K E U) (hn : 0 < M.n) {x : ℝ} (hx : 0 < x)
include S hn hx

/-- Cells with a given name. -/
theorem test_cells (v : M.Nam) {B : Finset (Fin 6)} (hB : (0 : Fin 6) ∉ B) :
    fail (spc t0 p0 h2 E U) (fun ω => |((univ.filter fun e : M.Cell => M.na e v.1 = v.2 ∧ ω (.inl e) ∈ B).card : ℝ) -
      M.n * cw p B| ≤ 3 * K + x) ≤ 2 * Real.exp (-2 * x ^ 2 / (3 * M.n)) := by
  have h := test t0 p0 h2 (E := E) (U := U) (univ.filter fun e : M.Cell => M.na e v.1 = v.2) (fun e => ![.inl e]) ![B] ![cw p B]
    (fun e _ e' _ j j' h => by
      rw [Subsingleton.elim j 0, Subsingleton.elim j' 0] at h ⊢; exact ⟨Sum.inl.inj h, rfl⟩) (card_cells v) hn one_pos
    (by norm_num) (fun j => by rw [Subsingleton.elim j 0]; exact hB) (fun e _ j => by rw [Subsingleton.elim j 0]; exact base_cell e B)
    (b := 3 * K) (by
      have := bad_cell S v
      have k : ((univ.filter fun e : M.Cell => M.na e v.1 = v.2).filter fun e => ¬∀ j : Fin 1, Adm E U ((![.inl e] : Fin 1 → Var M ι) j)) =
          (univ.filter fun e : M.Cell => M.na e v.1 = v.2).filter fun e => e ∉ E := by
        ext e; simp [Adm]
      rw [k]
      have : (((univ.filter fun e : M.Cell => M.na e v.1 = v.2).filter fun e => e ∉ E).card : ℝ) ≤ K := by exact_mod_cast this
      linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]) hx
  refine (fail_mono fun ω h => ?_).trans h
  simpa [filter_filter] using h

/-- Classes in which a given name has a given label. -/
theorem test_names (v : M.Nam) {B : Finset (Fin 6)} (hB : (0 : Fin 6) ∉ B) :
    fail (spc t0 p0 h2 E U) (fun ω => |((univ.filter fun i : ι => ω (.inr (i, v)) ∈ B).card : ℝ) -
      M.n * kw t p v.1 B| ≤ 3 * K + x) ≤ 2 * Real.exp (-2 * x ^ 2 / (3 * M.n)) := by
  have h := test t0 p0 h2 (E := E) (U := U) (univ : Finset ι) (fun i => ![.inr (i, v)]) ![B] ![kw t p v.1 B]
    (fun e _ e' _ j j' h => by
      rw [Subsingleton.elim j 0, Subsingleton.elim j' 0] at h ⊢; exact ⟨(Prod.mk.inj (Sum.inr.inj h)).1, rfl⟩)
    (by rw [card_univ]; exact S.card) hn one_pos
    (by norm_num) (fun j => by rw [Subsingleton.elim j 0]; exact hB) (fun e _ j => by rw [Subsingleton.elim j 0]; exact base_name e v B)
    (b := 3 * K) (by
      have := bad_index S v
      have k : (univ.filter fun i : ι => ¬∀ j : Fin 1, Adm E U ((![.inr (i, v)] : Fin 1 → Var M ι) j)) =
          univ.filter fun i => v ∈ U i := by
        ext e; simp [Adm]
      rw [k]
      have : ((univ.filter fun i => v ∈ U i).card : ℝ) ≤ K := by exact_mod_cast this
      linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]) hx
  refine (fail_mono fun ω h => ?_).trans h
  simpa using h

/-- Names of a given kind and with a given label in a class. -/
theorem test_class (i : ι) (k : Fin 3) {B : Finset (Fin 6)} (hB : (0 : Fin 6) ∉ B) :
    fail (spc t0 p0 h2 E U) (fun ω => |((univ.filter fun y : M.α => ω (.inr (i, (k, y))) ∈ B).card : ℝ) -
      M.n * kw t p k B| ≤ 3 * K + x) ≤ 2 * Real.exp (-2 * x ^ 2 / (3 * M.n)) := by
  have h := test t0 p0 h2 (E := E) (U := U) (univ : Finset M.α) (fun y => ![.inr (i, (k, y))]) ![B] ![kw t p k B]
    (fun e _ e' _ j j' h => by
      rw [Subsingleton.elim j 0, Subsingleton.elim j' 0] at h ⊢
      exact ⟨(Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2, rfl⟩) card_univ hn one_pos
    (by norm_num) (fun j => by rw [Subsingleton.elim j 0]; exact hB)
    (fun e _ j => by rw [Subsingleton.elim j 0]; exact base_name i (k, e) B)
    (b := 3 * K) (by
      have := bad_name S i k
      obtain ⟨k', hk'⟩ : ∃ k', k' = k := ⟨_, rfl⟩
      rw [← hk'] at this ⊢
      have k : (univ.filter fun y : M.α => ¬∀ j : Fin 1, Adm E U ((![.inr (i, (k', y))] : Fin 1 → Var M ι) j)) =
          univ.filter fun y => (k', y) ∈ U i := by
        ext e; simp [Adm]
      rw [k]
      have : ((univ.filter fun y : M.α => ((k', y) : M.Nam) ∈ U i).card : ℝ) ≤ K := by exact_mod_cast this
      linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]) hx
  refine (fail_mono fun ω h => ?_).trans h
  simpa using h

/-- Cells with a given name, and their two other names in a class. -/
theorem test_star (i : ι) (v : M.Nam) {k k' : Fin 3} (hk : k ≠ v.1) (hk' : k' ≠ v.1) (kk : k ≠ k') {B B' B'' : Finset (Fin 6)}
    (hB : (0 : Fin 6) ∉ B) (hB' : (0 : Fin 6) ∉ B') (hB'' : (0 : Fin 6) ∉ B'') :
    fail (spc t0 p0 h2 E U) (fun ω => |((univ.filter fun e : M.Cell => M.na e v.1 = v.2 ∧ ω (.inl e) ∈ B ∧
      ω (.inr (i, (k, M.na e k))) ∈ B' ∧ ω (.inr (i, (k', M.na e k'))) ∈ B'').card : ℝ) -
      M.n * (cw p B * kw t p k B' * kw t p k' B'')| ≤ 3 * K + x) ≤ 2 * Real.exp (-2 * x ^ 2 / (3 * M.n)) := by
  have h := test t0 p0 h2 (E := E) (U := U) (univ.filter fun e : M.Cell => M.na e v.1 = v.2)
    (fun e => ![.inl e, .inr (i, (k, M.na e k)), .inr (i, (k', M.na e k'))]) ![B, B', B''] ![cw p B, kw t p k B', kw t p k' B'']
    (fun e he e' he' j j' h => by
      have q : M.na e v.1 = M.na e' v.1 := (mem_filter.1 he).2.trans (mem_filter.1 he').2.symm
      fin_cases j <;> fin_cases j' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
      · exact ⟨h, rfl⟩
      · exact ⟨cell_unique hk h q, rfl⟩
      · exact absurd h.1 kk
      · exact absurd h.1.symm kk
      · exact ⟨cell_unique hk' h q, rfl⟩) (card_cells v) hn (by norm_num)
    le_rfl (fun j => by fin_cases j; exacts [hB, hB', hB'']) (fun e _ j => by
      fin_cases j; exacts [base_cell e B, base_name i (k, M.na e k) B', base_name i (k', M.na e k') B''])
    (b := 3 * K) (by
      have h1 := bad_cell S v
      have h2 := bad_other S i v hk
      have h3 := bad_other S i v hk'
      have sub : ((univ.filter fun e : M.Cell => M.na e v.1 = v.2).filter fun e => ¬∀ j : Fin 3, Adm E U
          ((![.inl e, .inr (i, (k, M.na e k)), .inr (i, (k', M.na e k'))] : Fin 3 → Var M ι) j)) ⊆
          (((univ.filter fun e : M.Cell => M.na e v.1 = v.2).filter fun e => e ∉ E) ∪
          ((univ.filter fun e : M.Cell => M.na e v.1 = v.2).filter fun e => (k, M.na e k) ∈ U i)) ∪
          ((univ.filter fun e : M.Cell => M.na e v.1 = v.2).filter fun e => (k', M.na e k') ∈ U i) := by
        intro e he
        obtain ⟨he, no⟩ := mem_filter.1 he
        simp only [mem_union, mem_filter (s := univ.filter _), he, true_and]
        by_contra! h
        exact no fun j => by fin_cases j; exacts [h.1.1, h.1.2, h.2]
      have : (((univ.filter fun e : M.Cell => M.na e v.1 = v.2).filter fun e => ¬∀ j : Fin 3, Adm E U
          ((![.inl e, .inr (i, (k, M.na e k)), .inr (i, (k', M.na e k'))] : Fin 3 → Var M ι) j))).card ≤ 3 * K := by
        refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
        have := card_union_le ((univ.filter fun e : M.Cell => M.na e v.1 = v.2).filter fun e => e ∉ E)
          ((univ.filter fun e : M.Cell => M.na e v.1 = v.2).filter fun e => (k, M.na e k) ∈ U i)
        omega
      exact_mod_cast this) hx
  refine (fail_mono fun ω h => ?_).trans h
  rw [Fin.prod_univ_three] at h
  simpa [filter_filter, Fin.forall_fin_succ] using h

/-- Classes in which the three names of a cell have given labels. -/
theorem test_cell (e : M.Cell) {B B' B'' : Finset (Fin 6)}
    (hB : (0 : Fin 6) ∉ B) (hB' : (0 : Fin 6) ∉ B') (hB'' : (0 : Fin 6) ∉ B'') :
    fail (spc t0 p0 h2 E U) (fun ω => |((univ.filter fun i : ι => ω (.inr (i, (0, M.na e 0))) ∈ B ∧
      ω (.inr (i, (1, M.na e 1))) ∈ B' ∧ ω (.inr (i, (2, M.na e 2))) ∈ B'').card : ℝ) -
      M.n * (kw t p 0 B * kw t p 1 B' * kw t p 2 B'')| ≤ 3 * K + x) ≤ 2 * Real.exp (-2 * x ^ 2 / (3 * M.n)) := by
  have h := test t0 p0 h2 (E := E) (U := U) (univ : Finset ι)
    (fun i => ![.inr (i, (0, M.na e 0)), .inr (i, (1, M.na e 1)), .inr (i, (2, M.na e 2))]) ![B, B', B'']
    ![kw t p 0 B, kw t p 1 B', kw t p 2 B'']
    (fun i _ i' _ j j' h => by
      fin_cases j <;> fin_cases j' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, Sum.inr.injEq, Prod.mk.injEq] at h
      all_goals first | exact ⟨h.1, rfl⟩ | exact absurd h.2.1 (by decide)) (by rw [card_univ]; exact S.card) hn (by norm_num)
    le_rfl (fun j => by fin_cases j; exacts [hB, hB', hB'']) (fun i _ j => by
      fin_cases j; exacts [base_name i (0, M.na e 0) B, base_name i (1, M.na e 1) B', base_name i (2, M.na e 2) B''])
    (b := 3 * K) (by
      have h1 := bad_index S (0, M.na e 0)
      have h2 := bad_index S (1, M.na e 1)
      have h3 := bad_index S (2, M.na e 2)
      have sub : (univ.filter fun i : ι => ¬∀ j : Fin 3, Adm E U
          ((![.inr (i, (0, M.na e 0)), .inr (i, (1, M.na e 1)), .inr (i, (2, M.na e 2))] : Fin 3 → Var M ι) j)) ⊆
          ((univ.filter fun i => ((0, M.na e 0) : M.Nam) ∈ U i) ∪ (univ.filter fun i => ((1, M.na e 1) : M.Nam) ∈ U i)) ∪
          (univ.filter fun i => ((2, M.na e 2) : M.Nam) ∈ U i) := by
        intro i hi
        have no := (mem_filter.1 hi).2
        simp only [mem_union, mem_filter, mem_univ, true_and]
        by_contra! h
        exact no fun j => by fin_cases j; exacts [h.1.1, h.1.2, h.2]
      have : (univ.filter fun i : ι => ¬∀ j : Fin 3, Adm E U
          ((![.inr (i, (0, M.na e 0)), .inr (i, (1, M.na e 1)), .inr (i, (2, M.na e 2))] : Fin 3 → Var M ι) j)).card ≤ 3 * K := by
        refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
        have := card_union_le (univ.filter fun i => ((0, M.na e 0) : M.Nam) ∈ U i) (univ.filter fun i => ((1, M.na e 1) : M.Nam) ∈ U i)
        omega
      exact_mod_cast this) hx
  refine (fail_mono fun ω h => ?_).trans h
  rw [Fin.prod_univ_three] at h
  simpa [Fin.forall_fin_succ] using h

end

end Groups.Typ
