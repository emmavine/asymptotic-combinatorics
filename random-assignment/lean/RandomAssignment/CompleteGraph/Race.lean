module

public import RandomAssignment.Half
public import RandomAssignment.Basic

/-!
# Exponential rows: memorylessness and proportional hazards
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped ENNReal

namespace RandomAssignment.CompleteGraph

/-- `min_b (x_b + e_b)`. -/
noncomputable def Y {β : Type*} [Fintype β] [Nonempty β] (e x : β → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun b => x b + e b

lemma expMeasure_Ioi {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    expMeasure ρ (Ioi t) = ENNReal.ofReal (exp (-(ρ * max t 0))) := by
  have := isProbabilityMeasure_expMeasure hρ
  have := nullSingleton_expMeasure ρ
  rw [measure_congr Ioi_ae_eq_Ici, ← expMeasure_real_Ici hρ, ofReal_measureReal]

lemma expMeasure_real_Iic {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    (expMeasure ρ).real (Iic t) = if 0 ≤ t then 1 - exp (-(ρ * t)) else 0 := by
  have := isProbabilityMeasure_expMeasure hρ
  rw [← cdf_eq_real, cdf_expMeasure_eq hρ]

/-- Memorylessness. -/
lemma expMeasure_restrict_Ioi {ρ : ℝ} (hρ : 0 < ρ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (expMeasure ρ).restrict (Ioi θ) =
      ENNReal.ofReal (exp (-(ρ * θ))) • (expMeasure ρ).map (fun x => θ + x) := by
  have := isProbabilityMeasure_expMeasure hρ
  have : IsFiniteMeasure (ENNReal.ofReal (exp (-(ρ * θ))) • (expMeasure ρ).map (fun x => θ + x)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine Measure.ext_of_Iic _ _ fun t => ?_
  have hpre : (fun x => θ + x) ⁻¹' Iic t = Iic (t - θ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  have hint : Iic t ∩ Ioi θ = Ioc θ t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc, and_comm]
  rw [Measure.restrict_apply measurableSet_Iic, Measure.smul_apply,
    Measure.map_apply (by fun_prop) measurableSet_Iic, hpre, hint, smul_eq_mul,
    ← ofReal_measureReal (μ := expMeasure ρ) (s := Ioc θ t),
    ← ofReal_measureReal (μ := expMeasure ρ) (s := Iic (t - θ)),
    ← ENNReal.ofReal_mul (exp_pos _).le]
  congr 1
  rw [expMeasure_real_Iic hρ]
  by_cases h : θ ≤ t
  · have hd : (expMeasure ρ).real (Ioc θ t)
        = (expMeasure ρ).real (Iic t) - (expMeasure ρ).real (Iic θ) := by
      rw [← Iic_sdiff_Iic, measureReal_sdiff (Set.Iic_subset_Iic.2 h) measurableSet_Iic]
    have h1 : exp (-(ρ * θ)) * exp (-(ρ * (t - θ))) = exp (-(ρ * t)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hd, expMeasure_real_Iic hρ, expMeasure_real_Iic hρ, if_pos (hθ.trans h), if_pos hθ,
      if_pos (by linarith)]
    linear_combination h1
  · rw [Ioc_eq_empty (fun hc => h hc.le), measureReal_empty, if_neg (by linarith), mul_zero]

lemma pi_restrict_shift {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (s : ∀ i, Set (X i))
    (k : ι → ℝ≥0∞) (hk : ∀ i, k i ≠ ∞) (f : ∀ i, X i → X i) (hf : ∀ i, Measurable (f i))
    (h : ∀ i, (μ i).restrict (s i) = k i • (μ i).map (f i)) :
    (Measure.pi μ).restrict (univ.pi s) =
      (∏ i, k i) • (Measure.pi μ).map (fun x i => f i (x i)) := by
  have : ∀ i, IsFiniteMeasure (k i • (μ i).map (f i)) := fun i => Measure.smul_finite _ (hk i)
  rw [Measure.restrict_pi_pi]
  simp_rw [h]
  refine Measure.pi_eq fun t ht => ?_
  have hm : Measurable (fun (x : ∀ i, X i) i => f i (x i)) :=
    measurable_pi_iff.2 fun i => by have := hf i; fun_prop
  have hpre : (fun (x : ∀ i, X i) i => f i (x i)) ⁻¹' univ.pi t = univ.pi fun i => f i ⁻¹' t i := by
    ext x
    simp [Set.mem_pi]
  rw [Measure.smul_apply, Measure.map_apply hm (MeasurableSet.univ_pi ht), hpre, Measure.pi_pi,
    smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.smul_apply, Measure.map_apply (hf i) (ht i), smul_eq_mul]

/-- One row of independent exponential costs of rate `ρ`. -/
noncomputable def rowLaw (β : Type*) [Fintype β] (ρ : ℝ) : Measure (β → ℝ) :=
  Measure.pi fun _ => expMeasure ρ

lemma rowLaw_prob (β : Type*) [Fintype β] {ρ : ℝ} (hρ : 0 < ρ) :
    IsProbabilityMeasure (rowLaw β ρ) := by
  have := isProbabilityMeasure_expMeasure hρ
  unfold rowLaw
  infer_instance

section
variable {β : Type*} [Fintype β] [Nonempty β]

lemma measurable_Y (e : β → ℝ) : Measurable (Y e) :=
  measurable_finset_inf _ _ fun b _ => by fun_prop

lemma lt_Y_iff (e x : β → ℝ) (t : ℝ) : t < Y e x ↔ ∀ b, t < x b + e b := by
  simp [Y, Finset.lt_inf'_iff]

lemma Y_add (θ e x : β → ℝ) : Y e (fun b => θ b + x b) = Y (fun b => θ b + e b) x := by
  unfold Y
  refine inf'_congr _ rfl fun b _ => by ring

/-- The cumulative hazard shared by all rows. -/
noncomputable def hazard (e : β → ℝ) (t : ℝ) : ℝ := ∑ b, max (t - e b) 0

omit [Nonempty β] in
lemma hazard_mono (e : β → ℝ) : Monotone (hazard e) := fun _ _ h =>
  Finset.sum_le_sum fun _ _ => max_le_max (by linarith) le_rfl

omit [Nonempty β] in
lemma continuous_hazard (e : β → ℝ) : Continuous (hazard e) := by
  unfold hazard
  fun_prop

lemma rowLaw_lt_Y {ρ : ℝ} (hρ : 0 < ρ) {e : β → ℝ} (he : ∀ b, 0 ≤ e b) (t : ℝ) :
    rowLaw β ρ {x | t < Y e x} = ENNReal.ofReal (exp (-(ρ * ∑ b, max (t - e b) 0))) := by
  have := isProbabilityMeasure_expMeasure hρ
  have hs : {x : β → ℝ | t < Y e x} = univ.pi fun b => Ioi (t - e b) := by
    ext x
    simp only [Set.mem_ofPred_eq, lt_Y_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioi]
    exact forall_congr' fun b => by constructor <;> intro h <;> linarith
  rw [hs, rowLaw, Measure.pi_pi]
  simp_rw [expMeasure_Ioi hρ]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le), ← Real.exp_sum,
    Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- The hazard at the minimum is exponential. -/
lemma rowLaw_map_hazard {ρ : ℝ} (hρ : 0 < ρ) {e : β → ℝ} (he : ∀ b, 0 ≤ e b) :
    (rowLaw β ρ).map (fun x => hazard e (Y e x)) = expMeasure ρ := by
  have := isProbabilityMeasure_expMeasure hρ
  have := rowLaw_prob β hρ
  have hm : Measurable fun x => hazard e (Y e x) :=
    (continuous_hazard e).measurable.comp (measurable_Y e)
  have := (Measure.isProbabilityMeasure_map_iff (μ := rowLaw β ρ) hm.aemeasurable).2 inferInstance
  have key : ∀ u, (rowLaw β ρ).map (fun x => hazard e (Y e x)) (Ioi u)
      = expMeasure ρ (Ioi u) := by
    intro u
    rw [Measure.map_apply hm measurableSet_Ioi, expMeasure_Ioi hρ]
    rcases lt_or_ge u 0 with hu | hu
    · have : (fun x => hazard e (Y e x)) ⁻¹' Ioi u = Set.univ := by
        refine eq_univ_of_forall fun x => hu.trans_le ?_
        exact Finset.sum_nonneg fun _ _ => le_max_right _ _
      rw [this, measure_univ, max_eq_right hu.le]
      simp
    · obtain ⟨b₀, _, hb₀⟩ := exists_min_image (univ : Finset β) e univ_nonempty
      have h0 : hazard e (e b₀) = 0 :=
        Finset.sum_eq_zero fun b _ => max_eq_right (by linarith [hb₀ b (mem_univ b)])
      have h1 : u ≤ hazard e (e b₀ + u) := by
        refine le_trans ?_ (single_le_sum (fun b _ => le_max_right (e b₀ + u - e b) 0) (mem_univ b₀))
        exact le_trans (by linarith) (le_max_left _ _)
      obtain ⟨g, hg, hgu⟩ := intermediate_value_Icc (by linarith : e b₀ ≤ e b₀ + u)
        (continuous_hazard e).continuousOn ⟨h0.symm ▸ hu, h1⟩
      have hset : (fun x => hazard e (Y e x)) ⁻¹' Ioi u = {x | g < Y e x} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
        constructor
        · intro h
          by_contra hc
          exact absurd (hazard_mono e (not_lt.1 hc)) (not_le.2 (hgu ▸ h))
        · intro h
          rw [← hgu]
          refine sum_lt_sum (fun b _ => max_le_max (by linarith) le_rfl) ⟨b₀, mem_univ _, ?_⟩
          have hg1 : e b₀ ≤ g := hg.1
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]
          linarith
      rw [hset, rowLaw_lt_Y hρ he, max_eq_left hu, ← hgu]
      rfl
  refine Measure.ext_of_Iic _ _ fun u => ?_
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, key]

end

lemma lintegral_exp_expMeasure {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 < Λ) :
    ∫⁻ u, ENNReal.ofReal (exp (-((Λ - ρ) * u))) ∂expMeasure ρ = ENNReal.ofReal (ρ / Λ) := by
  have h : expMeasure ρ = volume.withDensity (exponentialPDF ρ) := rfl
  have hmeas : ∀ r, Measurable (exponentialPDF r) := fun r =>
    (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [h, lintegral_withDensity_eq_lintegral_mul _ (hmeas ρ) (by fun_prop)]
  have hpt : ∀ u, (exponentialPDF ρ * fun u => ENNReal.ofReal (exp (-((Λ - ρ) * u)))) u
      = ENNReal.ofReal (ρ / Λ) * exponentialPDF Λ u := by
    intro u
    rw [Pi.mul_apply, exponentialPDF_eq, exponentialPDF_eq]
    split_ifs with hu
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have : exp (-(ρ * u)) * exp (-((Λ - ρ) * u)) = exp (-(Λ * u)) := by
        rw [← Real.exp_add]; ring_nf
      rw [mul_assoc, this]
      field_simp
    · simp
  simp_rw [hpt]
  rw [lintegral_const_mul _ (hmeas Λ), lintegral_exponentialPDF_eq_one hΛ, mul_one]

lemma race_fin {n : ℕ} {ρ : Fin (n + 1) → ℝ} (hρ : ∀ a, 0 < ρ a) (i : Fin (n + 1)) :
    Measure.pi (fun a => expMeasure (ρ a)) {U | ∀ a, a ≠ i → U i < U a}
      = ENNReal.ofReal (ρ i / ∑ a, ρ a) := by
  have : ∀ a, IsProbabilityMeasure (expMeasure (ρ a)) := fun a =>
    isProbabilityMeasure_expMeasure (hρ a)
  have hΛ : 0 < ∑ a, ρ a := sum_pos (fun a _ => hρ a) ⟨i, mem_univ i⟩
  have hmp := measurePreserving_piFinSuccAbove (fun a => expMeasure (ρ a)) i
  set A : Set (ℝ × (Fin n → ℝ)) := {q | ∀ j, q.1 < q.2 j} with hAdef
  have hA : MeasurableSet A := by
    have : A = ⋂ j, {q : ℝ × (Fin n → ℝ) | q.1 < q.2 j} := by
      ext q; simp [hAdef]
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)
  have hpre : {U : Fin (n + 1) → ℝ | ∀ a, a ≠ i → U i < U a}
      = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i ⁻¹' A := by
    ext U
    constructor
    · intro h j
      exact h _ (Fin.succAbove_ne i j)
    · intro h a ha
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ha
      exact h j
  rw [hpre, hmp.measure_preimage hA.nullMeasurableSet, Measure.prod_apply hA]
  have hsum : ∑ j, ρ (i.succAbove j) = (∑ a, ρ a) - ρ i := by
    rw [Fin.sum_univ_succAbove ρ i]; ring
  have hinner : ∀ u : ℝ, 0 ≤ u →
      Measure.pi (fun j => expMeasure (ρ (i.succAbove j))) (Prod.mk u ⁻¹' A)
        = ENNReal.ofReal (exp (-(((∑ a, ρ a) - ρ i) * u))) := by
    intro u hu
    have h1 : Prod.mk u ⁻¹' A = Set.univ.pi fun _ => Set.Ioi u := by
      ext v
      simp [hAdef, Set.mem_pi]
    rw [h1, Measure.pi_pi]
    simp_rw [expMeasure_Ioi (hρ _), max_eq_left hu]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le), ← Real.exp_sum,
      Finset.sum_neg_distrib, ← Finset.sum_mul, hsum]
  have hae : ∀ᵐ u ∂expMeasure (ρ i), 0 ≤ u := by
    rw [ae_iff]
    refine measure_mono_null (t := (Set.Ioi (0:ℝ))ᶜ) (fun x hx h => hx (le_of_lt h)) ?_
    rw [prob_compl_eq_zero_iff measurableSet_Ioi, expMeasure_Ioi (hρ i)]
    simp
  refine (lintegral_congr_ae (hae.mono fun u h => hinner u h)).trans ?_
  exact lintegral_exp_expMeasure (hρ i) hΛ

section race
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The race between independent exponential variables. -/
lemma race {ρ : ι → ℝ} (hρ : ∀ a, 0 < ρ a) (i : ι) :
    Measure.pi (fun a => expMeasure (ρ a)) {U | ∀ a, a ≠ i → U i < U a}
      = ENNReal.ofReal (ρ i / ∑ a, ρ a) := by
  have : ∀ a, IsProbabilityMeasure (expMeasure (ρ a)) := fun a =>
    isProbabilityMeasure_expMeasure (hρ a)
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  let e : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  have hmp := measurePreserving_piCongrLeft (fun a => expMeasure (ρ a)) e
  have hB : MeasurableSet {U : ι → ℝ | ∀ a, a ≠ i → U i < U a} := by
    have : {U : ι → ℝ | ∀ a, a ≠ i → U i < U a} = ⋂ a, ⋂ (_ : a ≠ i), {U | U i < U a} := by
      ext U; simp
    rw [this]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply a)
  have hpre : MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e ⁻¹' {U | ∀ a, a ≠ i → U i < U a}
      = {V : Fin (n + 1) → ℝ | ∀ k, k ≠ e.symm i → V (e.symm i) < V k} := by
    ext V
    have hV : ∀ k, MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e V (e k) = V k := fun k =>
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e V k
    have hVa : ∀ a, MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e V a = V (e.symm a) := by
      intro a
      simpa using hV (e.symm a)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hVa]
    constructor
    · intro h k hk
      have := h (e k) (fun hc => hk (by rw [← hc, e.symm_apply_apply]))
      simpa using this
    · intro h a ha
      exact h _ (fun hc => ha (e.symm.injective hc))
  rw [← hmp.measure_preimage hB.nullMeasurableSet, hpre,
    race_fin (fun k => hρ (e k)), e.apply_symm_apply, Equiv.sum_comp e ρ]

variable {β : Type*} [Fintype β] [Nonempty β]

/-- Proportional hazards: the strict minimiser is chosen proportionally to the rates. -/
lemma argmin_law {ρ : ι → ℝ} (hρ : ∀ a, 0 < ρ a) {e : β → ℝ} (he : ∀ b, 0 ≤ e b) (i : ι) :
    Measure.pi (fun a => rowLaw β (ρ a)) {x | ∀ a, a ≠ i → Y e (x i) < Y e (x a)}
      = ENNReal.ofReal (ρ i / ∑ a, ρ a) := by
  have : ∀ a, IsProbabilityMeasure (rowLaw β (ρ a)) := fun a => rowLaw_prob β (hρ a)
  have : ∀ a, IsProbabilityMeasure (expMeasure (ρ a)) := fun a =>
    isProbabilityMeasure_expMeasure (hρ a)
  set μ := Measure.pi (fun a => rowLaw β (ρ a)) with hμ
  let A : ι → Set (ι → β → ℝ) := fun i => {x | ∀ a, a ≠ i → Y e (x i) < Y e (x a)}
  have hY : ∀ a, Measurable fun x : ι → β → ℝ => Y e (x a) := fun a =>
    (measurable_Y e).comp (measurable_pi_apply a)
  have hAm : ∀ i, MeasurableSet (A i) := by
    intro i
    have : A i = ⋂ a, ⋂ (_ : a ≠ i), {x | Y e (x i) < Y e (x a)} := by
      ext x; simp [A]
    rw [this]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hY i) (hY a)
  have hge : ∀ i, ENNReal.ofReal (ρ i / ∑ a, ρ a) ≤ μ (A i) := by
    intro i
    have hm : ∀ a : ι, Measurable fun x : β → ℝ => hazard e (Y e x) := fun _ =>
      (continuous_hazard e).measurable.comp (measurable_Y e)
    have hmp : MeasurePreserving (fun (x : ι → β → ℝ) a => hazard e (Y e (x a))) μ
        (Measure.pi fun a => expMeasure (ρ a)) :=
      measurePreserving_pi _ _ fun a => ⟨hm a, rowLaw_map_hazard (hρ a) he⟩
    have hB : MeasurableSet {U : ι → ℝ | ∀ a, a ≠ i → U i < U a} := by
      have : {U : ι → ℝ | ∀ a, a ≠ i → U i < U a} = ⋂ a, ⋂ (_ : a ≠ i), {U | U i < U a} := by
        ext U; simp
      rw [this]
      exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply a)
    rw [← race hρ i, ← hmp.measure_preimage hB.nullMeasurableSet]
    refine measure_mono fun x hx a ha => ?_
    have h : hazard e (Y e (x i)) < hazard e (Y e (x a)) := hx a ha
    by_contra hc
    exact absurd (hazard_mono e (not_lt.1 hc)) (not_le.2 h)
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hi hj => ?_
    exact lt_asymm (hi j hij.symm) (hj i hij)
  have hle : ∑ i, μ (A i) ≤ 1 := by
    rw [← tsum_fintype (L := .unconditional ι), ← measure_iUnion hdisj hAm]
    exact prob_le_one
  have hΛ : 0 < ∑ a, ρ a := sum_pos (fun a _ => hρ a) ⟨i, mem_univ i⟩
  have hone : ∑ i, ENNReal.ofReal (ρ i / ∑ a, ρ a) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (div_pos (hρ a) hΛ).le), ← Finset.sum_div,
      div_self hΛ.ne', ENNReal.ofReal_one]
  refine le_antisymm ?_ (hge i)
  change μ (A i) ≤ _
  have hsum : ∑ j ∈ univ.erase i, ENNReal.ofReal (ρ j / ∑ a, ρ a) ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  refine (ENNReal.add_le_add_iff_right hsum).1 ?_
  calc μ (A i) + ∑ j ∈ univ.erase i, ENNReal.ofReal (ρ j / ∑ a, ρ a)
      ≤ μ (A i) + ∑ j ∈ univ.erase i, μ (A j) := add_le_add le_rfl (sum_le_sum fun j _ => hge j)
    _ = ∑ j, μ (A j) := add_sum_erase _ (fun j => μ (A j)) (mem_univ i)
    _ ≤ 1 := hle
    _ = ENNReal.ofReal (ρ i / ∑ a, ρ a) + ∑ j ∈ univ.erase i, ENNReal.ofReal (ρ j / ∑ a, ρ a) := by
        rw [add_sum_erase _ (fun j => ENNReal.ofReal (ρ j / ∑ a, ρ a)) (mem_univ i), hone]

/-- The same law inside a box, by memorylessness. -/
lemma argmin_box {ρ : ι → ℝ} (hρ : ∀ a, 0 < ρ a) {θ δ : β → ℝ} (hθ : ∀ b, 0 ≤ θ b)
    (hδ : ∀ b, 0 ≤ δ b) (i : ι) :
    Measure.pi (fun a => rowLaw β (ρ a))
        ({x | ∀ a b, θ b < x a b} ∩ {x | ∀ a, a ≠ i → Y δ (x i) < Y δ (x a)})
      = ENNReal.ofReal (ρ i / ∑ a, ρ a)
        * Measure.pi (fun a => rowLaw β (ρ a)) {x | ∀ a b, θ b < x a b} := by
  have : ∀ a, IsProbabilityMeasure (rowLaw β (ρ a)) := fun a => rowLaw_prob β (hρ a)
  have : ∀ a, IsProbabilityMeasure (expMeasure (ρ a)) := fun a =>
    isProbabilityMeasure_expMeasure (hρ a)
  set μ := Measure.pi (fun a => rowLaw β (ρ a)) with hμ
  set shift : (β → ℝ) → (β → ℝ) := fun x b => θ b + x b with hshift
  have hsm : Measurable shift := by
    rw [hshift]; fun_prop
  set K : ι → ℝ≥0∞ := fun a => ∏ b : β, ENNReal.ofReal (exp (-(ρ a * θ b))) with hK
  have hKt : ∀ a, K a ≠ ∞ := fun a =>
    ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hrow : ∀ a, (rowLaw β (ρ a)).restrict (univ.pi fun b => Ioi (θ b))
      = K a • (rowLaw β (ρ a)).map shift := fun a =>
    pi_restrict_shift (fun _ : β => expMeasure (ρ a)) (fun b => Ioi (θ b))
      (fun b => ENNReal.ofReal (exp (-(ρ a * θ b)))) (fun _ => ENNReal.ofReal_ne_top)
      (fun b x => θ b + x) (fun _ => by fun_prop)
      fun b => expMeasure_restrict_Ioi (hρ a) (hθ b)
  have hall := pi_restrict_shift (fun a => rowLaw β (ρ a))
    (fun _ => univ.pi fun b => Ioi (θ b)) K hKt (fun _ => shift) (fun _ => hsm) hrow
  have hbox : {x : ι → β → ℝ | ∀ a b, θ b < x a b}
      = univ.pi fun _ => univ.pi fun b => Ioi (θ b) := by
    ext x; simp [Set.mem_pi]
  have hsm' : Measurable fun (x : ι → β → ℝ) a => shift (x a) := by
    rw [hshift]; fun_prop
  have hAm : MeasurableSet {x : ι → β → ℝ | ∀ a, a ≠ i → Y δ (x i) < Y δ (x a)} := by
    have : {x : ι → β → ℝ | ∀ a, a ≠ i → Y δ (x i) < Y δ (x a)}
        = ⋂ a, ⋂ (_ : a ≠ i), {x | Y δ (x i) < Y δ (x a)} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ => measurableSet_lt
      ((measurable_Y δ).comp (measurable_pi_apply i))
      ((measurable_Y δ).comp (measurable_pi_apply a))
  have hboxm : μ {x | ∀ a b, θ b < x a b} = ∏ a, K a := by
    rw [hbox, ← Measure.restrict_apply_univ, hμ, hall, Measure.smul_apply,
      Measure.map_apply hsm' MeasurableSet.univ, preimage_univ, measure_univ, smul_eq_mul, mul_one]
  have hpre : (fun (x : ι → β → ℝ) a => shift (x a)) ⁻¹'
        {x | ∀ a, a ≠ i → Y δ (x i) < Y δ (x a)}
      = {x | ∀ a, a ≠ i → Y (fun b => θ b + δ b) (x i) < Y (fun b => θ b + δ b) (x a)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hshift, Y_add]
  rw [hboxm, inter_comm, ← Measure.restrict_apply hAm, hbox, hμ, hall, Measure.smul_apply,
    Measure.map_apply hsm' hAm, hpre,
    argmin_law hρ (fun b => add_nonneg (hθ b) (hδ b)) i, smul_eq_mul, mul_comm]

end race

end RandomAssignment.CompleteGraph
