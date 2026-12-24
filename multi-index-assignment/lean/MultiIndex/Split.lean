module

public import MultiIndex.Skeleton

/-!
# Splitting the costs

An exponential variable of mean one is the minimum of `x / a` and `y / (1 - a)` where `x` and `y`
are independent exponential variables of mean one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace MultiIndex

lemma exp_Ioi {t : ℝ} (ht : 0 ≤ t) : (expMeasure 1).real (Set.Ioi t) = Real.exp (-t) := by
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq one_pos, ite_eq_left ht, one_mul]
  ring

/-- The minimum of the two rescaled variables. -/
noncomputable def mn (a : ℝ) (p : ℝ × ℝ) : ℝ := min (p.1 / a) (p.2 / (1 - a))

lemma measurable_mn (a : ℝ) : Measurable (mn a) := by unfold mn; fun_prop

lemma mp_mn {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    MeasurePreserving (mn a) ((expMeasure 1).prod (expMeasure 1)) (expMeasure 1) := by
  refine ⟨measurable_mn a, ?_⟩
  have h1' : 0 < 1 - a := by linarith
  have hp : IsProbabilityMeasure (((expMeasure 1).prod (expMeasure 1)).map (mn a)) :=
    ⟨by rw [Measure.map_apply (measurable_mn a) MeasurableSet.univ]; simp⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (((expMeasure 1).prod (expMeasure 1)).map (mn a)).real _ = (expMeasure 1).real _
  have hc : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.real (Set.Iic t) = 1 - ν.real (Set.Ioi t) := by
    intro ν _
    rw [← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  rw [hc, hc, map_measureReal_apply (measurable_mn a) measurableSet_Ioi]
  congr 1
  have hset : mn a ⁻¹' Set.Ioi t = Set.Ioi (a * t) ×ˢ Set.Ioi ((1 - a) * t) := by
    ext p
    simp only [mn, Set.mem_preimage, Set.mem_Ioi, lt_min_iff, Set.mem_prod, lt_div_iff₀ h0,
      lt_div_iff₀ h1', mul_comm t]
  rw [hset, measureReal_prod_prod]
  by_cases ht : 0 ≤ t
  · rw [exp_Ioi ht, exp_Ioi (by positivity), exp_Ioi (by positivity), ← Real.exp_add]
    congr 1; ring
  · have hneg : ∀ s : ℝ, s ≤ 0 → (expMeasure 1).real (Set.Ioi s) = 1 := by
      intro s hs
      have : ∀ᵐ y ∂expMeasure 1, y ∈ Set.Ioi s := exp_ae_pos.mono fun y hy => hs.trans_lt hy
      have h2 : (expMeasure 1) (Set.Ioi s) = 1 := by
        refine le_antisymm prob_le_one ?_
        rw [← measure_univ (μ := expMeasure 1)]
        exact measure_mono_ae (this.mono fun y hy _ => hy)
      rw [measureReal_def, h2]; simp
    have ht' := (not_le.1 ht).le
    rw [hneg t ht', hneg _ (mul_nonpos_of_nonneg_of_nonpos h0.le ht'),
      hneg _ (mul_nonpos_of_nonneg_of_nonpos h1'.le ht'), one_mul]

variable {E : Type*} [Fintype E]

/-- The same for families of independent variables. -/
lemma mp_mn_pi {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    MeasurePreserving (fun (p : (E → ℝ) × (E → ℝ)) e => mn a (p.1 e, p.2 e))
      ((expPi E).prod (expPi E)) (expPi E) := by
  have h2 := measurePreserving_pi (fun _ : E => (expMeasure 1).prod (expMeasure 1))
    (fun _ : E => expMeasure 1) fun _ => mp_mn h0 h1
  have h3 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ E (fun _ => expMeasure 1)
    (fun _ => expMeasure 1)
  exact h2.comp h3.symm

end MultiIndex
