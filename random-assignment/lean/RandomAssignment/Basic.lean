module

public import RandomAssignment.Hypotheses

/-!
# Elementary facts on the costs
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Set

namespace RandomAssignment

variable {n : ℕ}

lemma expMeasure_Iio_zero : expMeasure 1 (Iio (0:ℝ)) = 0 := by
  unfold expMeasure gammaMeasure
  rw [withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

lemma ae_nonneg_cost (n : ℕ) : ∀ᵐ w ∂costLaw n, ∀ e, 0 ≤ w e := by
  rw [ae_all_iff]
  intro e
  have h : MeasurePreserving (Function.eval e) (costLaw n) (expMeasure 1) :=
    measurePreserving_eval (fun _ : Fin n × Fin n => expMeasure 1) e
  have h0 : ∀ᵐ x ∂expMeasure (1:ℝ), 0 ≤ x := by
    rw [ae_iff]
    simpa [not_le, Set.Iio] using expMeasure_Iio_zero
  exact h.quasiMeasurePreserving.ae h0

/-! ## The least cost -/

lemma measurable_finset_inf {α β : Type*} [MeasurableSpace β] {s : Finset α} (h : s.Nonempty)
    (f : α → β → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x => s.inf' h fun i => f i x := by
  induction h using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (mem_singleton_self a)
  | cons a s ha hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (hf a (mem_cons_self a s)).inf (ih fun i hi => hf i (mem_cons_of_mem hi))

lemma minCost_eq {E : Finset (Fin n × Fin n)} (h : (perfectMatchings E).Nonempty)
    (w : Fin n × Fin n → ℝ) :
    minCost E w = (perfectMatchings E).inf' h fun σ => ∑ i, w (i, σ i) := dif_pos h

lemma measurable_minCost (E : Finset (Fin n × Fin n)) : Measurable (minCost E) := by
  unfold minCost
  split_ifs with h
  · exact measurable_finset_inf h _ fun σ _ => by fun_prop
  · exact measurable_const

lemma minCost_nonneg (E : Finset (Fin n × Fin n)) {w : Fin n × Fin n → ℝ} (hw : ∀ e, 0 ≤ w e) :
    0 ≤ minCost E w := by
  unfold minCost
  split_ifs with h
  · exact Finset.le_inf' _ _ fun σ _ => sum_nonneg fun i _ => hw _
  · exact le_rfl

lemma measurable_penCost (lam : ℝ) (d : ℕ) (E : Finset (Fin n × Fin n)) :
    Measurable (penCost lam d E) :=
  measurable_finset_inf _ _ fun M _ => by fun_prop

lemma penCost_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (d : ℕ) (E : Finset (Fin n × Fin n))
    {w : Fin n × Fin n → ℝ} (hw : ∀ e, 0 ≤ w e) : 0 ≤ penCost lam d E w := by
  refine Finset.le_inf' _ _ fun M hM => ?_
  have hM' := (mem_filter.1 hM).2
  have hcard : M.card ≤ n := by
    have : M.card ≤ (univ : Finset (Fin n)).card :=
      card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
        fun a ha b hb hab => (hM' a ha b hb).1 hab
    simpa using this
  refine add_nonneg (sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg d) (hw e))
    (mul_nonneg hlam (sub_nonneg.2 (by exact_mod_cast hcard)))

lemma penCost_le_const (lam : ℝ) (d : ℕ) (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) :
    penCost lam d E w ≤ lam * n := by
  refine (Finset.inf'_le _ (empty_mem_matchings E)).trans_eq ?_
  simp

lemma penCost_mono {lam lam' : ℝ} (h : lam ≤ lam') (d : ℕ) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℝ) : penCost lam d E w ≤ penCost lam' d E w := by
  refine Finset.le_inf' _ _ fun M hM => (Finset.inf'_le _ hM).trans ?_
  have hM' := (mem_filter.1 hM).2
  have hcard : M.card ≤ n := by
    have : M.card ≤ (univ : Finset (Fin n)).card :=
      card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
        fun a ha b hb hab => (hM' a ha b hb).1 hab
    simpa using this
  have : lam * ((n:ℝ) - M.card) ≤ lam' * ((n:ℝ) - M.card) :=
    mul_le_mul_of_nonneg_right h (sub_nonneg.2 (by exact_mod_cast hcard))
  linarith

/-- A perfect matching is a matching without penalty. -/
lemma penCost_le_minCost {d : ℕ} {E : Finset (Fin n × Fin n)} (hd : 0 < d) (hE : IsRegular d E)
    (lam : ℝ) (w : Fin n × Fin n → ℝ) : penCost lam d E w ≤ d * minCost E w := by
  have hne := perfectMatchings_nonempty hd hE
  obtain ⟨σ, hσ, hmin⟩ := Finset.exists_mem_eq_inf' hne fun σ => ∑ i, w (i, σ i)
  have hσE : ∀ i, (i, σ i) ∈ E := (mem_filter.1 hσ).2
  set M : Finset (Fin n × Fin n) := univ.image fun i => (i, σ i) with hMdef
  have hinj : Function.Injective fun i : Fin n => (i, σ i) := fun a b h => (Prod.mk.inj h).1
  have hM : M ∈ matchings E := by
    refine mem_filter.2 ⟨mem_powerset.2 ?_, ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := mem_image.1 he
      exact hσE i
    · intro a ha b hb
      obtain ⟨i, _, rfl⟩ := mem_image.1 ha
      obtain ⟨j, _, rfl⟩ := mem_image.1 hb
      exact ⟨fun h => by simp only at h; rw [h], fun h => by
        have := σ.injective h; rw [this]⟩
  refine (Finset.inf'_le _ hM).trans_eq ?_
  rw [hMdef, sum_image fun a _ b _ h => hinj h, card_image_of_injective _ hinj, card_univ,
    Fintype.card_fin, sub_self, mul_zero, add_zero, ← mul_sum, minCost_eq hne, hmin]

/-! ## Rows of costs are independent -/

lemma measurePreserving_curry_cost (n : ℕ) :
    MeasurePreserving (fun (x : Fin n → Fin n → ℝ) (e : Fin n × Fin n) => x e.1 e.2)
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => expMeasure 1) (costLaw n) := by
  have hm : Measurable fun (x : Fin n → Fin n → ℝ) (e : Fin n × Fin n) => x e.1 e.2 := by
    fun_prop
  refine ⟨hm, ?_⟩
  unfold costLaw
  refine (Measure.pi_eq (μ := fun _ : Fin n × Fin n => expMeasure 1) fun s hs => ?_).symm
  have hpre : (fun (x : Fin n → Fin n → ℝ) (e : Fin n × Fin n) => x e.1 e.2) ⁻¹' Set.pi univ s
      = Set.pi univ fun i => Set.pi univ fun j => s (i, j) := by
    ext x
    simp [Set.mem_pi]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- McDiarmid's inequality for a function of the costs, one left vertex at a time. -/
theorem mcdiarmid_rows (hn : 0 < n) (f : (Fin n × Fin n → ℝ) → ℝ) (hf : Measurable f)
    (c : ℝ) (hc : 0 < c)
    (hbd : ∀ (i : Fin n) (w w' : Fin n × Fin n → ℝ), (∀ e, e.1 ≠ i → w e = w' e) →
      |f w - f w'| ≤ c) (a : ℝ) (ha : 0 ≤ a) :
    (costLaw n).real {w | a ≤ f w - ∫ y, f y ∂costLaw n} ≤ rexp (-(2 * a ^ 2) / (n * c ^ 2)) := by
  have hmp := measurePreserving_curry_cost n
  have hg : Measurable fun x : Fin n → Fin n → ℝ => f fun e => x e.1 e.2 :=
    hf.comp hmp.measurable
  have hmean : ∫ y, f y ∂costLaw n = ∫ x : Fin n → Fin n → ℝ, f (fun e => x e.1 e.2)
      ∂Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => expMeasure 1 := by
    rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable
  have h := mcdiarmid (fun _ : Fin n => Measure.pi fun _ : Fin n => expMeasure 1)
    (fun x => f fun e => x e.1 e.2) hg c hc hn
    (fun i x y hxy => hbd i _ _ fun e he => by rw [hxy e.1 he]) a ha
  rw [← hmean] at h
  refine le_of_eq_of_le ?_ h
  rw [measureReal_def, measureReal_def, ← hmp.measure_preimage]
  · rfl
  · exact (measurableSet_le measurable_const (hf.sub measurable_const)).nullMeasurableSet

/-! ## Integrability -/

lemma integrable_pow_expMeasure (q : ℕ) : Integrable (fun x : ℝ => x ^ q) (expMeasure 1) := by
  unfold expMeasure gammaMeasure
  have hpdf : Measurable (gammaPDF 1 1) := by
    unfold gammaPDF; exact (measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [integrable_withDensity_iff hpdf (ae_of_all _ fun x => by simp [gammaPDF])]
  have h0 := Real.GammaIntegral_convergent (s := q + 1) (by positivity)
  have h1 : IntegrableOn (fun x : ℝ => x ^ q * (gammaPDF 1 1 x).toReal) (Ioi 0) := by
    refine h0.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx' : (0:ℝ) ≤ x := le_of_lt hx
    simp only [gammaPDF, gammaPDFReal, if_pos hx', Real.Gamma_one, Real.rpow_one, div_one,
      sub_self, Real.rpow_zero, one_mul, mul_one, add_sub_cancel_right, Real.rpow_natCast]
    rw [ENNReal.toReal_ofReal (exp_pos _).le, mul_comm]
  have h2 : IntegrableOn (fun x : ℝ => x ^ q * (gammaPDF 1 1 x).toReal) (Iio 0) := by
    refine integrableOn_zero.congr_fun (fun x hx => ?_) measurableSet_Iio
    simp [gammaPDF, gammaPDFReal, not_le.2 (show x < 0 from hx)]
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0:ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨h2, h1⟩

lemma integrable_pow_cost (e : Fin n × Fin n) (q : ℕ) :
    Integrable (fun w : Fin n × Fin n → ℝ => w e ^ q) (costLaw n) := by
  have h : MeasurePreserving (Function.eval e) (costLaw n) (expMeasure 1) :=
    measurePreserving_eval (fun _ : Fin n × Fin n => expMeasure 1) e
  exact h.integrable_comp_of_integrable (integrable_pow_expMeasure q)

lemma integrable_cost (e : Fin n × Fin n) :
    Integrable (fun w : Fin n × Fin n → ℝ => w e) (costLaw n) := by
  simpa using integrable_pow_cost e 1

lemma abs_minCost_le (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) :
    |minCost E w| ≤ ∑ e, |w e| := by
  unfold minCost
  split_ifs with h
  · obtain ⟨σ, _, hmin⟩ := Finset.exists_mem_eq_inf' h fun σ => ∑ i, w (i, σ i)
    rw [hmin, Fintype.sum_prod_type]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    exact single_le_sum (f := fun j => |w (i, j)|) (fun _ _ => abs_nonneg _) (mem_univ (σ i))
  · rw [abs_zero]
    exact sum_nonneg fun e _ => abs_nonneg (w e)

lemma memLp_minCost (E : Finset (Fin n × Fin n)) (q : ℕ) (hq : q ≠ 0) :
    MemLp (minCost E) q (costLaw n) := by
  have h1 : ∀ e : Fin n × Fin n, MemLp (fun w : Fin n × Fin n → ℝ => |w e|) q (costLaw n) := by
    intro e
    have : MemLp (fun w : Fin n × Fin n → ℝ => w e) q (costLaw n) := by
      rw [← integrable_norm_rpow_iff (measurable_pi_apply e).aestronglyMeasurable
        (by exact_mod_cast hq) (by simp)]
      have := (integrable_pow_cost e q).norm
      simpa using this
    exact this.norm
  refine MemLp.mono' (memLp_finsetSum (univ) fun e _ => h1 e)
    (measurable_minCost E).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  simpa using abs_minCost_le E w

lemma integrable_minCost (E : Finset (Fin n × Fin n)) : Integrable (minCost E) (costLaw n) := by
  have := memLp_minCost (n := n) E 1 one_ne_zero
  rwa [Nat.cast_one, memLp_one_iff_integrable] at this

lemma integrable_penCost {lam : ℝ} (hlam : 0 ≤ lam) (d : ℕ) (E : Finset (Fin n × Fin n)) :
    Integrable (penCost lam d E) (costLaw n) := by
  refine Integrable.of_bound (measurable_penCost lam d E).aestronglyMeasurable (lam * n) ?_
  filter_upwards [ae_nonneg_cost n] with w hw
  rw [Real.norm_of_nonneg (penCost_nonneg hlam d E hw)]
  exact penCost_le_const lam d E w

end RandomAssignment
