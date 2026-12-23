module

public import Tours.Bundle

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

/-! ## Tours and `2`-factors -/

variable {n : ℕ}

lemma exists_tour (hn : 3 ≤ n) : ∃ M : Finset (Sym2 (Fin n)), IsTour M := by
  have h : Cov [List.finRange n] := by
    refine ⟨fun c hc => ?_, by simpa using List.nodup_finRange n, fun v => by simp⟩
    rw [List.mem_singleton] at hc
    subst hc
    rw [Ne, List.finRange_eq_nil_iff]; omega
  obtain ⟨M, hM, -⟩ := tour_of_cycle hn h (fun _ => 0)
  exact ⟨M, hM⟩

lemma IsTour.isTwoFactor {M : Finset (Sym2 (Fin n))} (h : IsTour M) : IsTwoFactor M := by
  classical
  obtain ⟨v, p, hp, rfl⟩ := h
  refine ⟨fun e he => ?_, fun w => ?_⟩
  · exact SimpleGraph.not_isDiag_of_mem_edgeSet _ (p.edges_subset_edgeSet (List.mem_toFinset.1 he))
  · have h1 := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support w)
    have h2 : {e ∈ p.edges.toFinset | w ∈ e}
        = (p.toSubgraph.neighborSet w).toFinset.image fun u => s(w, u) := by
      ext e
      simp only [mem_filter, List.mem_toFinset, mem_image, Set.mem_toFinset,
        SimpleGraph.Subgraph.mem_neighborSet, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
      constructor
      · rintro ⟨he, hw⟩
        obtain ⟨u, rfl⟩ := hw
        exact ⟨u, he, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hu, Sym2.mem_mk_left _ _⟩
    rw [h2, card_image_of_injective _ fun a b h => Sym2.congr_right.1 h, ← h1,
      Set.ncard_eq_toFinset_card']

lemma IsTwoFactor.card {M : Finset (Sym2 (Fin n))} (h : IsTwoFactor M) : #M = n := by
  classical
  have h1 : ∑ v : Fin n, #{e ∈ M | v ∈ e} = 2 * n := by
    rw [sum_congr rfl fun v _ => h.2 v, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_comm]
  have h2 : ∑ v : Fin n, #{e ∈ M | v ∈ e} = 2 * #M := by
    simp_rw [card_filter]
    rw [sum_comm]
    have : ∀ e ∈ M, (∑ v : Fin n, if v ∈ e then 1 else 0) = 2 := fun e he => by
      rw [← card_filter]
      have : univ.filter (fun v => v ∈ e) = e.toFinset := by ext; simp
      rw [this, Sym2.card_toFinset_of_not_isDiag e (h.1 e he)]
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
  omega

/-! ## The least cost -/

section
variable {Pr : Finset (Sym2 (Fin n)) → Prop}

lemma exists_leastCost (h : ∃ M, Pr M) (z : Sym2 (Fin n) → ℝ) :
    ∃ M, Pr M ∧ leastCost Pr z = ∑ e ∈ M, z e := by
  classical
  obtain ⟨M, hM⟩ := h
  have hne : ({M | Pr M} : Finset (Finset (Sym2 (Fin n)))).Nonempty := ⟨M, by simp [hM]⟩
  obtain ⟨M', hM', he⟩ := exists_mem_eq_inf' hne fun M => ∑ e ∈ M, z e
  refine ⟨M', (mem_filter.1 hM').2, ?_⟩
  unfold leastCost
  rw [dite_eq_left hne]; exact he

lemma measurable_leastCost : Measurable (leastCost Pr) := by
  classical
  unfold leastCost
  split_ifs with h
  · have := Finset.measurable_sup' (α := ℝᵒᵈ) h
      (f := fun M (z : Sym2 (Fin n) → ℝ) => OrderDual.toDual (∑ e ∈ M, z e))
    have h2 := Finset.inf'_induction (s := ({M | Pr M} : Finset (Finset (Sym2 (Fin n))))) h
      (fun M (z : Sym2 (Fin n) → ℝ) => ∑ e ∈ M, z e) (p := fun g => Measurable g)
      (fun a ha b hb => ha.min hb)
      (fun M _ => Finset.measurable_sum _ fun e _ => measurable_pi_apply e)
    convert h2 using 1
    ext z
    rw [Finset.inf'_apply]
  · exact measurable_const

lemma leastCost_nonneg {z : Sym2 (Fin n) → ℝ} (hz : ∀ e, 0 ≤ z e) : 0 ≤ leastCost Pr z := by
  classical
  unfold leastCost
  split_ifs with h
  · exact le_inf' _ _ fun M _ => sum_nonneg fun e _ => hz e
  · exact le_rfl

lemma leastCost_le_sum {z : Sym2 (Fin n) → ℝ} (hz : ∀ e, 0 ≤ z e) :
    leastCost Pr z ≤ ∑ e, z e := by
  classical
  by_cases h : ∃ M, Pr M
  · obtain ⟨M, hM⟩ := h
    exact (leastCost_le hM).trans (sum_le_univ_sum_of_nonneg hz)
  · unfold leastCost
    rw [dite_eq_right]
    · exact sum_nonneg fun e _ => hz e
    · rintro ⟨M, hM⟩; exact h ⟨M, (mem_filter.1 hM).2⟩

end

lemma factorCost_le_tourCost (hn : 3 ≤ n) (z : Sym2 (Fin n) → ℝ) : factorCost z ≤ tourCost z := by
  obtain ⟨M, hM, he⟩ := exists_leastCost (exists_tour hn) z
  unfold tourCost
  rw [he]
  exact leastCost_le (P := IsTwoFactor) hM.isTwoFactor

end Tours
