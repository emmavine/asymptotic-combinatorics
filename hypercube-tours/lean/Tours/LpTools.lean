module

public import Tours.Statement

/-!
# Tools for Theorem 1: an `L^p` criterion, tours and `2`-factors
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace Tours

/-- A higher moment bounded and convergence in probability give convergence in `L^p`. -/
lemma tendsto_eLpNorm_of_moment {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {f : ∀ n, Ω n → ℝ}
    (hf : ∀ n, Measurable (f n)) {p q : ℝ≥0∞} (hpq : p < q) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hq : ∀ᶠ n in atTop, eLpNorm (f n) q (P n) ≤ C)
    (hP : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ε < |f n ω|}) atTop (𝓝 0))
    (hp1 : 1 ≤ p) : Tendsto (fun n => eLpNorm (f n) p (P n)) atTop (𝓝 0) := by
  have hptop : p ≠ ⊤ := ne_top_of_lt hpq
  have hp : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set a : ℝ := 1 / p.toReal - 1 / q.toReal with ha
  have ha0 : 0 < a := by
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hptop
    rw [ha, sub_pos]
    by_cases h : q = ⊤
    · simp [h, hp0]
    · exact one_div_lt_one_div_of_lt hp0 ((ENNReal.toReal_lt_toReal hptop h).2 hpq)
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨ε, hε, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ e / 2 := by
    have h2 : e / 2 ≠ 0 := (ENNReal.half_pos he.ne').ne'
    by_cases h : e / 2 = ⊤
    · exact ⟨1, one_pos, by rw [h]; exact le_top⟩
    · exact ⟨(e/2).toReal, ENNReal.toReal_pos h2 h, (ENNReal.ofReal_toReal h).le⟩
  have h1 : Tendsto (fun n => C * (P n {ω | ε < |f n ω|}) ^ a) atTop (𝓝 0) := by
    have h2 := (hP ε hε).ennrpow_const a
    rw [ENNReal.zero_rpow_of_pos ha0] at h2
    have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr hC)
    rwa [mul_zero] at h3
  filter_upwards [hq, (ENNReal.tendsto_nhds_zero.1 h1) (e/2) (ENNReal.half_pos he.ne')]
    with n hn hn2
  set S := {ω | ε < |f n ω|} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (hf n).abs
  have hsplit : f n = S.indicator (f n) + Sᶜ.indicator (f n) := (S.indicator_self_add_compl _).symm
  have h4 : eLpNorm (Sᶜ.indicator (f n)) p (P n) ≤ ENNReal.ofReal ε := by
    have h5 : ∀ᵐ ω ∂P n, ‖Sᶜ.indicator (f n) ω‖ ≤ ε := ae_of_all _ fun ω => by
      by_cases h : ω ∈ S
      · rw [Set.indicator_of_notMem (by simpa using h), norm_zero]; exact hε.le
      · rw [Set.indicator_of_mem (by simpa using h), Real.norm_eq_abs]
        exact not_lt.1 h
    refine (eLpNorm_le_of_ae_bound ((hf n).indicator hSm.compl).aestronglyMeasurable h5).trans ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
  have h6 : eLpNorm (S.indicator (f n)) p (P n) ≤ C * (P n S) ^ a := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hSm.nullMeasurableSet]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le
      (hf n).aestronglyMeasurable).trans ?_
    rw [Measure.restrict_apply_univ]
    gcongr
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hn
  calc eLpNorm (f n) p (P n)
      = eLpNorm (S.indicator (f n) + Sᶜ.indicator (f n)) p (P n) := by rw [← hsplit]
    _ ≤ eLpNorm (S.indicator (f n)) p (P n) + eLpNorm (Sᶜ.indicator (f n)) p (P n) :=
        eLpNorm_add_le hp1
    _ ≤ e / 2 + e / 2 := add_le_add (h6.trans hn2) (h4.trans hεe)
    _ = e := ENNReal.add_halves e

end Tours
