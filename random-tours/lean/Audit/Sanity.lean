module

public import Tours.Main

/-!
# The definitions are not degenerate

In Mathlib, the infimum of an empty family and the integral of a function which is not integrable have default values.
This file checks that the statements of `Challenge.lean` do not rest on them: tours exist when `n ≥ 3`, the least costs
are measurable, a tour has `n` edges, and for every `s > 0` there is a law of costs which satisfies the hypotheses of
Theorem 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace Tours

variable {n : ℕ}

/-- When `n ≥ 3` there is a tour and a `2`-factor, so the least costs are not the default value `0`. -/
theorem tour_and_factor_exist (hn : 3 ≤ n) :
    (∃ M : Finset (Sym2 (Fin n)), IsTour M) ∧ ∃ M : Finset (Sym2 (Fin n)), IsTwoFactor M :=
  ⟨exists_tour hn, (exists_tour hn).imp fun _ h => h.isTwoFactor⟩

theorem measurable_tourCost : Measurable (tourCost (n := n)) := measurable_leastCost

theorem measurable_factorCost : Measurable (factorCost (n := n)) := measurable_leastCost

/-- A `2`-factor of `n` vertices has `n` edges. -/
theorem card_of_isTwoFactor {M : Finset (Sym2 (Fin n))} (h : IsTwoFactor M) : #M = n := by
  have h2 : ∀ e ∈ M, #(univ.filter fun v => v ∈ e) = 2 := by
    intro e he
    have : (univ.filter fun v => v ∈ e) = e.toFinset := by ext v; simp [Sym2.mem_toFinset]
    rw [this, Sym2.card_toFinset_of_not_isDiag e (h.1 e he)]
  have key : ∑ v : Fin n, #{e ∈ M | v ∈ e} = ∑ e ∈ M, #(univ.filter fun v => v ∈ e) := by
    simp only [card_filter]
    exact sum_comm
  rw [sum_congr rfl fun v _ => h.2 v, sum_congr rfl h2] at key
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at key
  omega

/-- With all costs equal to one, the least cost of a tour is `n`. -/
theorem tourCost_one (hn : 3 ≤ n) : tourCost (n := n) (fun _ => 1) = n := by
  obtain ⟨M, hM, he⟩ := exists_leastCost (exists_tour hn) (fun _ : Sym2 (Fin n) => (1:ℝ))
  unfold tourCost
  rw [he, sum_const, card_of_isTwoFactor hM.isTwoFactor, nsmul_eq_mul, mul_one]

/-- For every `s > 0`, the law of `U^(1/s)`, with `U` uniform on `[0,1]`, is a law of costs with all its moments. -/
theorem exists_isCostLaw {s : ℝ} (hs : 0 < s) :
    ∃ ρ : Measure ℝ, IsCostLaw s ρ ∧ ∀ p : ℝ≥0∞, MemLp id p ρ := by
  set U : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1) with hU
  have hUp : IsProbabilityMeasure U := ⟨by simp [hU]⟩
  set f : ℝ → ℝ := fun x => x ^ (1/s) with hf
  have hfm : Measurable f := by fun_prop
  have h01 : ∀ᵐ x ∂U, x ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hρ : IsProbabilityMeasure (U.map f) :=
    ⟨by rw [Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨U.map f, ⟨hρ, ?_, ?_⟩, fun p => ?_⟩
  · rw [Measure.map_apply hfm measurableSet_Iio, measure_eq_zero_iff_ae_notMem]
    filter_upwards [h01] with x hx
    simpa [hf] using Real.rpow_nonneg hx.1 (1/s)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    have hts : 0 < t ^ s := Real.rpow_pos_of_pos ht.1 s
    have h1 : f ⁻¹' Set.Iic t ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 (t ^ s) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, hf]
      constructor
      · rintro ⟨h, h0, -⟩
        refine ⟨h0, ?_⟩
        have := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h hs.le
        rwa [← Real.rpow_mul h0, one_div_mul_cancel hs.ne', Real.rpow_one] at this
      · rintro ⟨h0, h⟩
        refine ⟨?_, h0, h.trans (Real.rpow_le_one ht.1.le ht.2.le hs.le)⟩
        have := Real.rpow_le_rpow h0 h (one_div_nonneg.2 hs.le)
        rwa [← Real.rpow_mul ht.1.le, mul_one_div_cancel hs.ne', Real.rpow_one] at this
    rw [map_measureReal_apply hfm measurableSet_Iic, measureReal_def, hU,
      Measure.restrict_apply (hfm measurableSet_Iic), h1, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hts.le, div_self hts.ne']
  · refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    refine (ae_map_iff hfm.aemeasurable (measurableSet_le measurable_norm measurable_const)).2 ?_
    filter_upwards [h01] with x hx
    change ‖x ^ (1/s)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _)]
    exact Real.rpow_le_one hx.1 hx.2 (one_div_nonneg.2 hs.le)

/-- The hypotheses of Theorem 1 can be met for every `s > 0` and every `p`. -/
theorem hypotheses_satisfiable {s : ℝ} (hs : 0 < s) (p : ℝ≥0∞) :
    ∃ ρ μ : Measure ℝ, IsCostLaw s ρ ∧ MemLp id p ρ ∧ IsSolution 2 s μ := by
  obtain ⟨ρ, h1, h2⟩ := exists_isCostLaw hs
  obtain ⟨μ, hμ, -⟩ := (equationSolved 2 s (by norm_num) hs).1
  exact ⟨ρ, μ, h1, h2 p, hμ⟩

end Tours
