module

public import RandomAssignment.CompleteGraph.Greedy

/-!
# The exact formula `E C(K_{n,n}) = ∑_{k ≤ n} 1/k²` and the limit `π²/6`

One extra row of rate `λ` is added to an `m × n` table of mean one exponential costs; the
probability that it is used by the optimal matching of size `r` is computed in two ways.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped ENNReal

namespace RandomAssignment.CompleteGraph

/-- Rates: `t` for the extra row, one for the others. -/
def rate (m : ℕ) (t : ℝ) : Fin (m + 1) → ℝ := Fin.cons t fun _ => 1

lemma rate_pos {m : ℕ} {t : ℝ} (ht : 0 < t) (a : Fin (m + 1)) : 0 < rate m t a := by
  refine Fin.cases ?_ (fun _ => ?_) a <;> simp [rate, ht]

/-- The law of an `m × n` table of mean one costs. -/
noncomputable abbrev unit (m n : ℕ) : Measure (Fin m → Fin n → ℝ) := law (Fin n) fun _ => 1

instance (m n : ℕ) : IsProbabilityMeasure (unit m n) := law_prob fun _ => one_pos

/-- `E C_r(K_{m,n})`. -/
noncomputable def V (m n r : ℕ) : ℝ := ∫ w, cmin w r univ ∂unit m n

/-! ## Integrability -/

lemma ae_nonneg_unit (m n : ℕ) : ∀ᵐ w ∂unit m n, ∀ a b, 0 ≤ w a b := by
  have h := ae_pos_rows (β := Fin n) (ρ := fun _ : Fin m => (1:ℝ)) fun _ => one_pos
  exact h.mono fun w hw a b => (hw a b).le

lemma integrable_total (m n : ℕ) :
    Integrable (fun w : Fin m → Fin n → ℝ => ∑ a, ∑ b, w a b) (unit m n) := by
  have : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (rowLaw (Fin n) 1) := rowLaw_prob _ one_pos
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  have h1 := measurePreserving_eval (fun _ : Fin m => rowLaw (Fin n) 1) a
  have h2 := measurePreserving_eval (fun _ : Fin n => expMeasure (1:ℝ)) b
  have h3 : Integrable (fun x : ℝ => x) (expMeasure 1) := by
    simpa using integrable_pow_expMeasure 1
  exact (h2.comp h1).integrable_comp_of_integrable h3

lemma integrable_cmin (m n r : ℕ) (T : Finset (Fin n)) :
    Integrable (fun w : Fin m → Fin n → ℝ => cmin w r T) (unit m n) := by
  refine (integrable_total m n).mono' (measurable_cmin r T).aestronglyMeasurable
    ((ae_nonneg_unit m n).mono fun w hw => ?_)
  rw [norm_of_nonneg (cmin_nonneg hw r T)]
  exact cmin_le_total hw r T

/-! ## Removing a column -/

lemma cmin_map_cols {α β β' : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype β'] [DecidableEq β'] (w : α → β → ℝ) (g : β' ↪ β) {r : ℕ}
    (hr : r ≤ Fintype.card β') :
    cmin w r (univ.map g) = cmin (fun a b => w a (g b)) r univ := by
  unfold cmin
  split_ifs with h
  · refine inf'_congr h rfl fun S hS => ?_
    have h' := c_map w (Function.Embedding.refl α) g (S := S) (T := univ)
      (by rw [(mem_powersetCard.1 hS).2, card_univ]; exact hr)
    rwa [Finset.map_refl] at h'
  · rfl

lemma integral_cmin_erase {m n r : ℕ} (hr : r ≤ n) (b : Fin (n + 1)) :
    ∫ w, cmin w r (univ.erase b) ∂unit m (n + 1) = V m n r := by
  have : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (rowLaw (Fin (n + 1)) 1) := rowLaw_prob _ one_pos
  have : IsProbabilityMeasure (rowLaw (Fin n) 1) := rowLaw_prob _ one_pos
  have hrow : MeasurePreserving (fun (x : Fin (n + 1) → ℝ) (j : Fin n) => x (b.succAbove j))
      (rowLaw (Fin (n + 1)) 1) (rowLaw (Fin n) 1) :=
    (measurePreserving_snd (μ := expMeasure (1:ℝ)) (ν := rowLaw (Fin n) 1)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => expMeasure (1:ℝ)) b)
  have hmp : MeasurePreserving
      (fun (w : Fin m → Fin (n + 1) → ℝ) a (j : Fin n) => w a (b.succAbove j))
      (unit m (n + 1)) (unit m n) :=
    measurePreserving_pi _ _ fun _ => hrow
  have hu : (univ : Finset (Fin (n + 1))).erase b = univ.map b.succAboveEmb := by
    ext x
    simp [Fin.exists_succAbove_eq_iff]
  have hpt : ∀ w : Fin m → Fin (n + 1) → ℝ, cmin w r (univ.erase b)
      = cmin (fun a j => w a (b.succAbove j)) r univ := by
    intro w
    rw [hu]
    exact cmin_map_cols w b.succAboveEmb (by simpa using hr)
  simp_rw [hpt]
  rw [V, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (measurable_cmin r univ).aestronglyMeasurable]

/-! ## The probability that the extra row is unused -/

noncomputable def f (m r : ℕ) (t : ℝ) : ℝ := ∏ i ∈ range r, ((m:ℝ) - i) / ((m:ℝ) - i + t)

lemma sum_unused {m n : ℕ} {t : ℝ} (ht : 0 < t) {k : ℕ} (hm : k ≤ m) (hn : k ≤ n) [NeZero n] :
    ∑ l ∈ (lists (Fin (m + 1)) k).filter (fun l => (0 : Fin (m + 1)) ∉ l),
        law (Fin n) (rate m t) (H l)
      = ENNReal.ofReal (f m k t) := by
  have hρ := rate_pos (m := m) ht
  have := law_prob (β := Fin n) hρ
  induction k with
  | zero => simp [lists, f, H, filter_singleton]
  | succ k ih =>
    have hf : f m (k + 1) t = f m k t * (((m:ℝ) - k) / ((m:ℝ) - k + t)) := prod_range_succ _ _
    have hmk : (0:ℝ) < (m:ℝ) - k := by
      have : (k:ℝ) + 1 ≤ m := by exact_mod_cast hm
      linarith
    have hfk : 0 ≤ f m k t := by
      refine prod_nonneg fun i hi => ?_
      have : (i:ℝ) ≤ m := by
        have := mem_range.1 hi
        exact_mod_cast (by omega : i ≤ m)
      exact div_nonneg (by linarith) (by linarith)
    rw [hf, ENNReal.ofReal_mul hfk, ← ih (by omega) (by omega), sum_filter, sum_lists_succ,
      sum_mul, sum_filter]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨hlnd, hlen⟩ := lists_spec hl
    have hc := card_toFinset_lists hl
    split_ifs with h0
    · refine sum_eq_zero fun a _ => ?_
      rw [if_neg]
      exact fun h => h (List.mem_cons_of_mem _ h0)
    have h0' : (0 : Fin (m + 1)) ∈ univ \ l.toFinset :=
      mem_sdiff.2 ⟨mem_univ _, fun h => h0 (List.mem_toFinset.1 h)⟩
    set A := (univ \ l.toFinset).erase (0 : Fin (m + 1)) with hA
    have hcardA : A.card = m - k := by
      rw [hA, card_erase_of_mem h0', card_sdiff_of_subset (subset_univ _), card_univ,
        Fintype.card_fin, hc]
      omega
    have hone : ∀ a ∈ A, rate m t a = 1 := by
      intro a ha
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_mem_erase ha)
      simp [rate]
    have hsumA : ∑ a ∈ A, rate m t a = (m:ℝ) - k := by
      rw [sum_congr rfl hone, sum_const, hcardA, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega : k ≤ m)]
    have hΛ : ∑ a ∈ univ \ l.toFinset, rate m t a = (m:ℝ) - k + t := by
      rw [← sum_erase_add _ _ h0', ← hA, hsumA]
      simp [rate]
    have hstep : ∀ a ∈ univ \ l.toFinset,
        (if (0 : Fin (m + 1)) ∉ a :: l then law (Fin n) (rate m t) (H (a :: l)) else 0)
        = if a ≠ 0 then ENNReal.ofReal (rate m t a / ((m:ℝ) - k + t))
            * law (Fin n) (rate m t) (H l) else 0 := by
      intro a ha
      have hal : a ∉ l := fun h => (mem_sdiff.1 ha).2 (List.mem_toFinset.2 h)
      have hiff : (0 : Fin (m + 1)) ∉ a :: l ↔ a ≠ 0 := by
        rw [List.mem_cons, not_or]
        exact ⟨fun h => Ne.symm h.1, fun h => ⟨Ne.symm h, h0⟩⟩
      rw [law_H_cons hρ hlnd hal (by rw [hc, Fintype.card_fin]; omega), hΛ]
      exact if_congr hiff rfl rfl
    rw [sum_congr rfl hstep, ← sum_filter, filter_ne' (univ \ l.toFinset) (0 : Fin (m + 1)), ← hA,
      ← sum_mul, ← ENNReal.ofReal_sum_of_nonneg
        (fun a _ => div_nonneg (hρ a).le (by linarith)), ← sum_div, hsumA, mul_comm]

/-! ## The exact identity -/

/-- The sum over the columns `b` of `C_r - C_{r-1}(b removed)`. -/
noncomputable def X {m n : ℕ} (r : ℕ) (u : Fin m → Fin n → ℝ) (b : Fin n) : ℝ :=
  cmin u r univ - cmin u (r - 1) (univ.erase b)

lemma measurable_X {m n r : ℕ} (b : Fin n) :
    Measurable fun u : Fin m → Fin n → ℝ => X r u b :=
  (measurable_cmin r univ).sub (measurable_cmin _ _)

/-- The deterministic content: the extra row is used iff one of its costs is below `X`. -/
lemma used_iff {m n r : ℕ} [NeZero n] (hr : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n)
    (w : Fin (m + 1) → Fin n → ℝ) {l : List (Fin (m + 1))} (hl : l ∈ lists (Fin (m + 1)) r)
    (hw : w ∈ H l) :
    ((0 : Fin (m + 1)) ∉ l → ∀ b, X r (fun i => w i.succ) b ≤ w 0 b) ∧
    ((0 : Fin (m + 1)) ∈ l → ∃ b, w 0 b ≤ X r (fun i => w i.succ) b) := by
  set u : Fin m → Fin n → ℝ := fun i => w i.succ with hu
  set e : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩ with he
  obtain ⟨hlnd, hlen⟩ := lists_spec hl
  have hc := card_toFinset_lists hl
  have hopt : c w l.toFinset univ = cmin w r univ := by
    rw [← hlen]
    exact c_eq_cmin_of_mem_H hlnd hw (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; omega)
  have hmap : ∀ (S : Finset (Fin m)) (T : Finset (Fin n)), S.card ≤ T.card →
      c w (S.map e) T = c u S T := by
    intro S T h
    have h' := c_map w e (Function.Embedding.refl (Fin n)) (S := S) (T := T) h
    rwa [Finset.map_refl] at h'
  -- row sets avoiding the extra row
  have hpre : ∀ S : Finset (Fin (m + 1)), (0 : Fin (m + 1)) ∉ S →
      ∃ S' : Finset (Fin m), S'.map e = S := by
    intro S h0
    refine ⟨univ.filter fun i => i.succ ∈ S, ?_⟩
    ext a
    simp only [Finset.mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro ha
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show a ≠ 0 from fun h => h0 (h ▸ ha))
      exact ⟨j, ha, rfl⟩
  have hle : cmin w r univ ≤ cmin u r univ := by
    obtain ⟨S, hS, hSc⟩ := exists_cmin u (r := r) (by simpa using hm) (univ : Finset (Fin n))
    rw [← hSc, ← hmap S univ (by rw [hS, card_univ, Fintype.card_fin]; exact hn)]
    exact cmin_le (by rw [card_map, hS])
  have h0e : ∀ S : Finset (Fin m), (0 : Fin (m + 1)) ∉ S.map e := by
    intro S h
    obtain ⟨i, _, hi⟩ := mem_map.1 h
    exact Fin.succ_ne_zero i hi
  constructor
  · intro h0 b
    have h0S : (0 : Fin (m + 1)) ∉ l.toFinset := fun h => h0 (List.mem_toFinset.1 h)
    obtain ⟨S, hS⟩ := hpre _ h0S
    have hScard : S.card = r := by rw [← hc, ← hS, card_map]
    have hge : cmin u r univ ≤ cmin w r univ := by
      rw [← hopt, ← hS, hmap S univ (by rw [hScard, card_univ, Fintype.card_fin]; exact hn)]
      exact cmin_le hScard
    obtain ⟨S1, hS1, hS1c⟩ := exists_cmin u (r := r - 1) (by rw [Fintype.card_fin]; omega)
      (univ.erase b)
    have hcard : (univ.erase b).card = n - 1 := by
      rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]
    have h1 : cmin w r univ ≤ c w (insert 0 (S1.map e)) univ :=
      cmin_le (by rw [card_insert_of_notMem (h0e S1), card_map, hS1]; omega)
    have h2 : c w (insert 0 (S1.map e)) univ ≤ w 0 b + c w (S1.map e) (univ.erase b) := by
      rw [c_insert w (h0e S1) (by rw [card_map, hS1, card_univ, Fintype.card_fin]; omega)
        univ_nonempty]
      exact inf'_le _ (mem_univ b)
    rw [hmap S1 _ (by rw [hS1, hcard]; omega), hS1c] at h2
    unfold X
    linarith
  · intro h0
    have h0S : (0 : Fin (m + 1)) ∈ l.toFinset := List.mem_toFinset.2 h0
    set S0 := l.toFinset.erase 0 with hS0
    have hS0card : S0.card = r - 1 := by rw [hS0, card_erase_of_mem h0S, hc]
    have h00 : (0 : Fin (m + 1)) ∉ S0 := notMem_erase _ _
    obtain ⟨S, hS⟩ := hpre _ h00
    have hScard : S.card = r - 1 := by rw [← hS0card, ← hS, card_map]
    have hins : l.toFinset = insert 0 S0 := (insert_erase h0S).symm
    have h1 := c_insert w h00 (T := univ) (by rw [hS0card, card_univ, Fintype.card_fin]; omega)
      univ_nonempty
    rw [← hins, hopt] at h1
    obtain ⟨b, _, hb⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin n))
      (fun b => w 0 b + c w S0 (univ.erase b))
    refine ⟨b, ?_⟩
    have h2 : cmin u (r - 1) (univ.erase b) ≤ c w S0 (univ.erase b) := by
      rw [← hS, hmap S _ (by
        rw [hScard, card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]; omega)]
      exact cmin_le hScard
    rw [hb] at h1
    unfold X
    linarith

lemma ae_nonneg_X {m n r : ℕ} (hr : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n) :
    ∀ᵐ u ∂unit m n, ∀ b, 0 ≤ X r u b := by
  refine (ae_nonneg_unit m n).mono fun u hu b => sub_nonneg.2 ?_
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  exact cmin_erase_le hu (by simpa using hm) (by simpa using hn) b

/-- `E exp(-λ Z) = f(λ)` with `Z = ∑_b X_b`. -/
theorem laplace {m n r : ℕ} (hr : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n) {t : ℝ} (ht : 0 < t) :
    ∫ u, exp (-(t * ∑ b, X r u b)) ∂unit m n = f m r t := by
  have : NeZero n := ⟨by omega⟩
  have hρ := rate_pos (m := m) ht
  have := law_prob (β := Fin n) hρ
  have : IsProbabilityMeasure (expMeasure t) := isProbabilityMeasure_expMeasure ht
  have : IsProbabilityMeasure (rowLaw (Fin n) t) := rowLaw_prob _ ht
  have := nullSingleton_expMeasure t
  set μ := law (Fin n) (rate m t) with hμ
  -- splitting off the extra row
  have hsplit : MeasurePreserving (fun w : Fin (m + 1) → Fin n → ℝ => (w 0, fun i => w i.succ))
      μ ((rowLaw (Fin n) t).prod (unit m n)) := by
    have : ∀ a, IsProbabilityMeasure (rowLaw (Fin n) (rate m t a)) := fun a =>
      rowLaw_prob (Fin n) (hρ a)
    have h := measurePreserving_piFinSuccAbove (fun a => rowLaw (Fin n) (rate m t a)) 0
    have h1 : rate m t 0 = t := rfl
    have h2 : ∀ j : Fin m, rate m t ((0 : Fin (m + 1)).succAbove j) = 1 := fun j => by
      simp [rate]
    simp only [h1, h2] at h
    exact h
  set G : Set (Fin (m + 1) → Fin n → ℝ) :=
    ⋃ l ∈ (lists (Fin (m + 1)) r).filter (fun l => (0 : Fin (m + 1)) ∉ l), H l with hG
  have hGm : μ G = ENNReal.ofReal (f m r t) := by
    rw [hG, measure_biUnion_finset (fun l hl l' hl' hne => H_disjoint (mem_filter.1 hl).1
      (mem_filter.1 hl').1 hne) (fun l _ => measurableSet_H l)]
    exact sum_unused ht hm hn
  set A : Set ((Fin n → ℝ) × (Fin m → Fin n → ℝ)) := {q | ∀ b, X r q.2 b ≤ q.1 b} with hAdef
  have hA : MeasurableSet A := by
    have : A = ⋂ b, {q : (Fin n → ℝ) × (Fin m → Fin n → ℝ) | X r q.2 b ≤ q.1 b} := by
      ext q; simp [hAdef]
    rw [this]
    exact MeasurableSet.iInter fun b =>
      measurableSet_le ((measurable_X b).comp measurable_snd) (by fun_prop)
  have htie : ∀ᵐ w ∂μ, ∀ b, w 0 b ≠ X r (fun i => w i.succ) b := by
    rw [ae_all_iff]
    intro b
    have hE : MeasurableSet {q : (Fin n → ℝ) × (Fin m → Fin n → ℝ) | q.1 b = X r q.2 b} :=
      measurableSet_eq_fun (by fun_prop) ((measurable_X b).comp measurable_snd)
    have h0 : ((rowLaw (Fin n) t).prod (unit m n)) {q | q.1 b = X r q.2 b} = 0 := by
      rw [Measure.prod_apply_symm hE]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun u => ?_)
      have h1 := measurePreserving_eval (fun _ : Fin n => expMeasure t) b
      have h2 := h1.measure_preimage (s := {X r u b}) (measurableSet_singleton _).nullMeasurableSet
      rw [measure_singleton] at h2
      exact h2
    rw [← hsplit.measure_preimage hE.nullMeasurableSet] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0
  have heq : μ G = μ ((fun w => (w 0, fun i => w i.succ)) ⁻¹' A) := by
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [htie, ae_mem_H (β := Fin n) hρ (k := r) (by rw [Fintype.card_fin]; omega)
      (by simpa using hn)] with w hw ⟨l, hl, hwl⟩
    have key := used_iff hr hm hn w hl hwl
    constructor
    · intro hG'
      obtain ⟨l', hl', hwl'⟩ := Set.mem_iUnion₂.1 hG'
      obtain ⟨h1, h2⟩ := mem_filter.1 hl'
      exact (used_iff hr hm hn w h1 hwl').1 h2
    · intro hA'
      refine Set.mem_iUnion₂.2 ⟨l, mem_filter.2 ⟨hl, fun h0 => ?_⟩, hwl⟩
      obtain ⟨b, hb⟩ := key.2 h0
      exact hw b (le_antisymm hb (hA' b))
  rw [hGm, hsplit.measure_preimage hA.nullMeasurableSet, Measure.prod_apply_symm hA] at heq
  have hfib : ∀ᵐ u ∂unit m n, rowLaw (Fin n) t ((fun x => (x, u)) ⁻¹' A)
      = ENNReal.ofReal (exp (-(t * ∑ b, X r u b))) := by
    filter_upwards [ae_nonneg_X hr hm hn] with u hu
    have h1 : (fun x => (x, u)) ⁻¹' A = Set.univ.pi fun b => Set.Ici (X r u b) := by
      ext x
      simp [hAdef, Set.mem_pi, Pi.le_def]
    rw [h1, rowLaw, Measure.pi_pi]
    have h2 : ∀ b, expMeasure t (Set.Ici (X r u b))
        = ENNReal.ofReal (exp (-(t * X r u b))) := by
      intro b
      rw [← measure_congr Ioi_ae_eq_Ici, expMeasure_Ioi ht, max_eq_left (hu b)]
    simp_rw [h2]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le), ← Real.exp_sum,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [lintegral_congr_ae hfib] at heq
  have hfnn : 0 ≤ f m r t := by
    refine prod_nonneg fun i hi => ?_
    have : (i:ℝ) ≤ m := by
      have := mem_range.1 hi
      exact_mod_cast (by omega : i ≤ m)
    exact div_nonneg (by linarith) (by linarith)
  have hmeas : Measurable fun u : Fin m → Fin n → ℝ => exp (-(t * ∑ b, X r u b)) :=
    (((Finset.measurable_sum _ fun b _ => measurable_X b).const_mul t).neg).exp
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (exp_pos _).le)
    hmeas.aestronglyMeasurable, ← heq, ENNReal.toReal_ofReal hfnn]

/-! ## Letting the rate of the extra row go to zero -/

lemma hasDerivAt_f {m r : ℕ} (hm : r ≤ m) :
    HasDerivAt (f m r) (-∑ i ∈ range r, 1 / ((m:ℝ) - i)) 0 := by
  have hpos : ∀ i ∈ range r, (0:ℝ) < (m:ℝ) - i := by
    intro i hi
    have : (i:ℝ) < m := by
      have := mem_range.1 hi
      exact_mod_cast (by omega : i < m)
    linarith
  have h : ∀ i ∈ range r, HasDerivAt (fun t => ((m:ℝ) - i) / ((m:ℝ) - i + t))
      (-(1 / ((m:ℝ) - i))) 0 := by
    intro i hi
    have h0 := (hpos i hi).ne'
    have h1 : HasDerivAt (fun t : ℝ => (m:ℝ) - i + t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add _
    refine ((hasDerivAt_const (0:ℝ) ((m:ℝ) - i)).div h1 (by simpa using h0)).congr_deriv ?_
    rw [add_zero]
    field_simp
    ring
  have hp := HasDerivAt.fun_finsetProd h
  refine hp.congr_deriv ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have : ∏ j ∈ (range r).erase i, ((m:ℝ) - j) / ((m:ℝ) - j + 0) = 1 :=
    prod_eq_one fun j hj => by
      rw [add_zero, div_self (hpos j (mem_of_mem_erase hj)).ne']
  rw [this, one_smul]

/-- `E ∑_b X_b = ∑_{i<r} 1/(m-i)`. -/
theorem integral_sum_X {m n r : ℕ} (hr : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n) :
    ∫ u, ∑ b, X r u b ∂unit m n = ∑ i ∈ range r, 1 / ((m:ℝ) - i) := by
  set Z : (Fin m → Fin n → ℝ) → ℝ := fun u => ∑ b, X r u b with hZ
  have hZm : Measurable Z := Finset.measurable_sum _ fun b _ => measurable_X b
  have hZi : Integrable Z (unit m n) :=
    integrable_finsetSum _ fun b _ => (integrable_cmin m n r univ).sub (integrable_cmin m n _ _)
  have hZ0 : ∀ᵐ u ∂unit m n, 0 ≤ Z u :=
    (ae_nonneg_X hr hm hn).mono fun u hu => sum_nonneg fun b _ => hu b
  set t : ℕ → ℝ := fun k => 1 / ((k:ℝ) + 1) with ht
  have htpos : ∀ k, 0 < t k := fun k => by positivity
  have ht0 : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => (htpos k).ne'⟩
  have hexp : ∀ k, Integrable (fun u => exp (-(t k * Z u))) (unit m n) := by
    intro k
    refine (integrable_const (1:ℝ)).mono' ((hZm.const_mul _).neg.exp).aestronglyMeasurable
      (hZ0.mono fun u hu => ?_)
    rw [norm_of_nonneg (exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (htpos k).le hu))
  -- left side, by dominated convergence
  have hL : Tendsto (fun k => ∫ u, (t k)⁻¹ * (1 - exp (-(t k * Z u))) ∂unit m n) atTop
      (𝓝 (∫ u, Z u ∂unit m n)) := by
    refine tendsto_integral_of_dominated_convergence Z (fun k => ?_) hZi (fun k => ?_) ?_
    · exact ((((hZm.const_mul _).neg.exp).const_sub 1).const_mul _).aestronglyMeasurable
    · refine hZ0.mono fun u hu => ?_
      have h1 : exp (-(t k * Z u)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (htpos k).le hu))
      have h2 := Real.add_one_le_exp (-(t k * Z u))
      rw [norm_of_nonneg (mul_nonneg (inv_nonneg.2 (htpos k).le) (by linarith)),
        inv_mul_le_iff₀ (htpos k)]
      linarith
    · refine ae_of_all _ fun u => ?_
      have hd : HasDerivAt (fun s => 1 - exp (-(s * Z u))) (Z u) 0 := by
        have h := ((((hasDerivAt_id (0:ℝ)).mul_const (Z u)).neg).exp).const_sub 1
        simpa using h
      have h := (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp ht0
      simpa [Function.comp_def] using h
  -- right side, from the derivative of `f`
  have hR : Tendsto (fun k => ∫ u, (t k)⁻¹ * (1 - exp (-(t k * Z u))) ∂unit m n) atTop
      (𝓝 (∑ i ∈ range r, 1 / ((m:ℝ) - i))) := by
    have h := ((hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_f hm)).comp ht0).neg
    rw [neg_neg] at h
    refine h.congr fun k => ?_
    have h0 : f m r 0 = 1 := by
      refine prod_eq_one fun i hi => ?_
      have : (i:ℝ) < m := by
        have := mem_range.1 hi
        exact_mod_cast (by omega : i < m)
      rw [add_zero, div_self (by linarith : (m:ℝ) - i ≠ 0)]
    rw [integral_const_mul, integral_sub (integrable_const _) (hexp k),
      laplace hr hm hn (htpos k)]
    simp only [Function.comp_apply, zero_add, h0, smul_eq_mul, integral_const, probReal_univ,
      mul_one]
    ring
  exact tendsto_nhds_unique hL hR

/-- Wästlund's recursion. -/
theorem recursion {m n r : ℕ} (hr : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n + 1) :
    ((n:ℝ) + 1) * (V m (n + 1) r - V m n (r - 1)) = ∑ i ∈ range r, 1 / ((m:ℝ) - i) := by
  rw [← integral_sum_X hr hm hn]
  unfold X
  rw [integral_finsetSum _ (fun b _ => ?_)]
  swap
  · exact (integrable_cmin m _ r univ).sub (integrable_cmin m _ _ _)
  have h : ∀ b : Fin (n + 1),
      ∫ u, cmin u r univ - cmin u (r - 1) (univ.erase b) ∂unit m (n + 1)
        = V m (n + 1) r - V m n (r - 1) := by
    intro b
    rw [integral_sub (integrable_cmin m _ r univ) (integrable_cmin m _ _ _),
      integral_cmin_erase (by omega) b]
    rfl
  simp_rw [h]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]

/-! ## The square table -/

lemma sum_range_reflect_inv (n : ℕ) :
    ∑ i ∈ range n, 1 / ((n:ℝ) - i) = ∑ i ∈ range n, 1 / ((i:ℝ) + 1) := by
  rw [← sum_range_reflect (fun i => 1 / ((i:ℝ) + 1)) n]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.1 hi
  rw [Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ring_nf

lemma double_sum (n : ℕ) :
    ∑ q ∈ range n, (∑ i ∈ range (q + 1), 1 / ((n:ℝ) - i)) / ((q:ℝ) + 1)
      = ∑ k ∈ range n, 1 / ((k:ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
    -- the new table
    have h1 : ∀ q : ℕ, ∑ i ∈ range (q + 1), 1 / (((n + 1 : ℕ) : ℝ) - i)
        = (∑ i ∈ range q, 1 / ((n:ℝ) - i)) + 1 / ((n:ℝ) + 1) := by
      intro q
      rw [sum_range_succ']
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        push_cast
        ring_nf
      · push_cast
        ring
    have hA : ∑ q ∈ range (n + 1),
          (∑ i ∈ range (q + 1), 1 / (((n + 1 : ℕ) : ℝ) - i)) / ((q:ℝ) + 1)
        = (∑ q ∈ range (n + 1), (∑ i ∈ range q, 1 / ((n:ℝ) - i)) / ((q:ℝ) + 1))
          + (∑ q ∈ range (n + 1), 1 / ((q:ℝ) + 1)) / ((n:ℝ) + 1) := by
      rw [sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [h1]
      ring
    have hB : ∑ q ∈ range n, (∑ i ∈ range (q + 1), 1 / ((n:ℝ) - i)) / ((q:ℝ) + 1)
        = (∑ q ∈ range n, (∑ i ∈ range q, 1 / ((n:ℝ) - i)) / ((q:ℝ) + 1))
          + ∑ q ∈ range n, 1 / ((n:ℝ) - q) / ((q:ℝ) + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_range_succ, add_div]
    have hC : ∑ q ∈ range n, 1 / ((n:ℝ) - q) / ((q:ℝ) + 1)
        = 2 * (∑ q ∈ range n, 1 / ((q:ℝ) + 1)) / ((n:ℝ) + 1) := by
      have h : ∀ q ∈ range n, 1 / ((n:ℝ) - q) / ((q:ℝ) + 1)
          = (1 / ((q:ℝ) + 1) + 1 / ((n:ℝ) - q)) / ((n:ℝ) + 1) := by
        intro q hq
        have : (q:ℝ) < n := by exact_mod_cast mem_range.1 hq
        have h2 : (n:ℝ) - q ≠ 0 := by linarith
        have h3 : (q:ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [sum_congr rfl h, ← sum_div, sum_add_distrib, sum_range_reflect_inv, two_mul]
    rw [hA, sum_range_succ (fun q => (∑ i ∈ range q, 1 / ((n:ℝ) - i)) / ((q:ℝ) + 1)),
      sum_range_succ (fun q : ℕ => 1 / ((q:ℝ) + 1)),
      sum_range_succ (fun k : ℕ => 1 / ((k:ℝ) + 1) ^ 2), ← ih, hB, hC, sum_range_reflect_inv]
    field_simp
    ring

lemma V_zero (m n : ℕ) : V m n 0 = 0 := by
  simp [V, cmin_zero]

/-- **Parisi's formula**, for the table of costs. -/
theorem V_square (n : ℕ) : V n n n = ∑ k ∈ range n, 1 / ((k:ℝ) + 1) ^ 2 := by
  have h : ∀ q, q ≤ n →
      V n q q = ∑ j ∈ range q, (∑ i ∈ range (j + 1), 1 / ((n:ℝ) - i)) / ((j:ℝ) + 1) := by
    intro q
    induction q with
    | zero => simp [V_zero]
    | succ q ih =>
      intro hq
      have hrec := recursion (m := n) (n := q) (r := q + 1) (by omega) hq le_rfl
      rw [Nat.add_sub_cancel] at hrec
      rw [sum_range_succ, ← ih (by omega), ← hrec]
      field_simp
      ring
  rw [h n le_rfl, double_sum]

end RandomAssignment.CompleteGraph
