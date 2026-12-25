module

public import Tours.Concentration
public import Tours.LpTools

/-!
# Theorem 1: unbounded costs
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace Tours

variable {s : ℝ} {ρ μ : Measure ℝ}

/-- The law of the capped cost. -/
noncomputable def capped (t : ℝ) (ρ : Measure ℝ) : Measure ℝ := ρ.map fun x => min x t

lemma measurable_cap (t : ℝ) : Measurable fun x : ℝ => min x t := measurable_id.min measurable_const

lemma isCostLaw_capped (hρ : IsCostLaw s ρ) {t : ℝ} (ht : 0 < t) : IsCostLaw s (capped t ρ) := by
  have := hρ.prob
  refine ⟨⟨by unfold capped; rw [Measure.map_apply (measurable_cap t) MeasurableSet.univ]; simp⟩,
    ?_, ?_⟩
  · unfold capped
    rw [Measure.map_apply (measurable_cap t) measurableSet_Iio]
    have : (fun x : ℝ => min x t) ⁻¹' Set.Iio 0 = Set.Iio 0 := by
      ext x; simp [min_lt_iff, not_lt.2 ht.le]
    rw [this]; exact hρ.nonneg
  · refine hρ.zero.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with u hu
    unfold capped
    rw [map_measureReal_apply (measurable_cap t) measurableSet_Iic]
    have : (fun x : ℝ => min x t) ⁻¹' Set.Iic u = Set.Iic u := by
      ext x; simp [min_le_iff, not_le.2 hu.2]
    rw [this]

lemma capped_Ioi (t : ℝ) (ρ : Measure ℝ) : capped t ρ (Set.Ioi t) = 0 := by
  unfold capped
  rw [Measure.map_apply (measurable_cap t) measurableSet_Ioi]
  have : (fun x : ℝ => min x t) ⁻¹' Set.Ioi t = ∅ := by
    ext x; simp
  rw [this, measure_empty]

/-! ## The uniform law is a law of costs -/

/-- The uniform law on `[0, 1]` is a cost law of pseudo-dimension one. -/
lemma isCostLaw_uniform : IsCostLaw 1 (volume.restrict (Set.Icc (0:ℝ) 1)) := by
  refine ⟨⟨by simp⟩, ?_, ?_⟩
  · rw [Measure.restrict_apply measurableSet_Iio]
    have : Set.Iio (0:ℝ) ∩ Set.Icc 0 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩
      exact absurd h1 (not_lt.2 h2)
    rw [this, measure_empty]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    have : Set.Iic t ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ht.2.le⟩
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, this, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal ht.1.le, Real.rpow_one, div_self ht.1.ne']

end Tours
