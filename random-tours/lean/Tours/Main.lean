module

public import Tours.Limit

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

lemma mp_capped (hρ : IsCostLaw s ρ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    MeasurePreserving (fun (z : Sym2 (Fin n) → ℝ) e => min (z e) t) (costs n ρ)
      (costs n (capped t ρ)) := by
  have := hρ.prob
  have := (isCostLaw_capped hρ ht).prob
  exact measurePreserving_pi _ _ fun _ => ⟨measurable_cap t, rfl⟩

/-- The bounded case, on the original costs. -/
lemma tendsto_capped (hρ : IsCostLaw s ρ) {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞} {β : ℝ}
    {D : ∀ n, (Sym2 (Fin n) → ℝ) → ℝ} (hD : ∀ n, Measurable (D n))
    (h : Tendsto (fun n : ℕ => eLpNorm (fun z => (n:ℝ) ^ (1/s - 1) * D n z - β) p
      (costs n (capped t ρ))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => eLpNorm (fun z => (n:ℝ) ^ (1/s - 1) * D n (fun e => min (z e) t) - β) p
      (costs n ρ)) atTop (𝓝 0) := by
  refine h.congr fun n => ?_
  exact (eLpNorm_comp_measurePreserving (((hD n).const_mul _).sub_const β).aestronglyMeasurable
    (mp_capped hρ ht n)).symm

/-- From the capped costs to the costs. -/
lemma of_capped (hρ : IsCostLaw s ρ) (h2 : ρ (Set.Ici 2) ≠ 0) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) (hm : MemLp id p ρ) {β : ℝ}
    (Pr : ∀ n, Finset (Sym2 (Fin n)) → Prop) (hPr : ∀ n, 3 ≤ n → ∃ M, Pr n M)
    (hA : Tendsto (fun n : ℕ => eLpNorm (fun z => (n:ℝ) ^ (1/s - 1) *
      leastCost (Pr n) (fun e => min (z e) 2) - β) p (costs n ρ)) atTop (𝓝 0))
    (hB : Tendsto (fun n : ℕ => eLpNorm (fun z => (n:ℝ) ^ (1/s - 1) *
      leastCost (Pr n) (fun e => min (z e) 1) - β) p (costs n ρ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => eLpNorm (fun z => (n:ℝ) ^ (1/s - 1) * leastCost (Pr n) z - β) p
      (costs n ρ)) atTop (𝓝 0) := by
  have := hρ.prob
  set ν : Measure ℝ := ρ[|Set.Ici 2] with hν
  have hνp : IsProbabilityMeasure ν := cond_isProbabilityMeasure h2
  set K : ℝ≥0∞ := eLpNorm (fun v : ℝ => v - 2) p ν with hK
  have hKtop : K ≠ ⊤ := by
    have h3 : MemLp id p ν := by
      rw [hν]
      exact (hm.restrict (Set.Ici 2)).smul_measure (ENNReal.inv_ne_top.2 h2)
    exact (h3.sub (memLp_const (2:ℝ))).eLpNorm_lt_top.ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  -- the coupling
  set g : ℝ × ℝ → ℝ := fun q => if q.1 < 2 then q.1 else q.2 with hg
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_fst measurable_snd
  have hmg : MeasurePreserving g (ρ.prod ν) ρ := by
    refine ⟨hgm, Measure.ext fun S hS => ?_⟩
    rw [Measure.map_apply hgm hS]
    have e1 : g ⁻¹' S = ((S ∩ Set.Iio 2) ×ˢ Set.univ) ∪ (Set.Ici 2 ×ˢ S) := by
      ext ⟨u, v⟩
      by_cases h : u < 2
      · simp [hg, h, not_le.2 h]
      · simp [hg, h, not_lt.1 h]
    have hd : Disjoint ((S ∩ Set.Iio (2:ℝ)) ×ˢ (Set.univ : Set ℝ)) (Set.Ici 2 ×ˢ S) := by
      rw [Set.disjoint_left]
      rintro ⟨u, v⟩ ⟨⟨-, h⟩, -⟩ ⟨h', -⟩
      exact absurd (show u < 2 from h) (not_lt.2 h')
    rw [e1, measure_union hd (measurableSet_Ici.prod hS), Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one, hν, cond_apply measurableSet_Ici, ← mul_assoc,
      ENNReal.mul_inv_cancel h2 (measure_ne_top _ _), one_mul]
    have e2 : S ∩ Set.Iio 2 = S \ Set.Ici 2 := by ext x; simp
    rw [e2, Set.inter_comm (Set.Ici 2), add_comm]
    exact measure_inter_add_diff S measurableSet_Ici
  have hmp : ∀ n : ℕ, MeasurePreserving
      (fun (x : (Sym2 (Fin n) → ℝ) × (Sym2 (Fin n) → ℝ)) e => g (x.1 e, x.2 e))
      ((costs n ρ).prod (costs n ν)) (costs n ρ) := by
    intro n
    have a := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Sym2 (Fin n)) (fun _ => ρ)
      (fun _ => ν)).symm
    have b : MeasurePreserving (fun (y : Sym2 (Fin n) → ℝ × ℝ) e => g (y e))
        (Measure.pi fun _ => ρ.prod ν) (costs n ρ) := measurePreserving_pi _ _ fun _ => hmg
    exact b.comp a
  -- the excess
  have hmain : ∀ n : ℕ, 3 ≤ n →
      eLpNorm (fun z => leastCost (Pr n) z - leastCost (Pr n) (fun e => min (z e) 2)) p (costs n ρ)
      ≤ K * eLpNorm (fun z => leastCost (Pr n) (fun e => min (z e) 2)
          - leastCost (Pr n) (fun e => min (z e) 1)) p (costs n ρ) := by
    intro n hn
    set D : (Sym2 (Fin n) → ℝ) → ℝ := leastCost (Pr n) with hD
    have hDm : Measurable D := measurable_leastCost
    have hcm : ∀ t : ℝ, Measurable fun z : Sym2 (Fin n) → ℝ => D (fun e => min (z e) t) :=
      fun t => hDm.comp (measurable_pi_iff.2 fun e => (measurable_pi_apply e).min measurable_const)
    set Δ : (Sym2 (Fin n) → ℝ) → ℝ := fun z => D z - D (fun e => min (z e) 2) with hΔ
    have hΔm : Measurable Δ := hDm.sub (hcm 2)
    set E : (Sym2 (Fin n) → ℝ) → ℝ :=
      fun z => D (fun e => min (z e) 2) - D (fun e => min (z e) 1) with hE
    have hEm : Measurable E := (hcm 2).sub (hcm 1)
    have hνn : IsProbabilityMeasure (costs n ν) := by unfold costs; infer_instance
    have hVm : ∀ e : Sym2 (Fin n), MeasurePreserving (fun V : Sym2 (Fin n) → ℝ => V e)
        (costs n ν) ν := fun e => measurePreserving_eval (fun _ : Sym2 (Fin n) => ν) e
    have hV2 : ∀ᵐ V ∂costs n ν, ∀ e, 2 ≤ V e := by
      have h3 : ∀ᵐ v ∂ν, (2:ℝ) ≤ v := by rw [hν]; exact ae_cond_mem measurableSet_Ici
      exact ae_all_iff.2 fun e => (hVm e).quasiMeasurePreserving.ae h3
    set H := fun (x : (Sym2 (Fin n) → ℝ) × (Sym2 (Fin n) → ℝ)) e => g (x.1 e, x.2 e) with hH
    have hΔH : eLpNorm Δ p (costs n ρ) = eLpNorm (Δ ∘ H) p ((costs n ρ).prod (costs n ν)) :=
      (eLpNorm_comp_measurePreserving hΔm.aestronglyMeasurable (hmp n)).symm
    have hinner : ∀ U : Sym2 (Fin n) → ℝ,
        ∫⁻ V, ‖Δ (H (U, V))‖ₑ ^ p.toReal ∂costs n ν ≤ (K * ‖E U‖ₑ) ^ p.toReal := by
      intro U
      obtain ⟨M, hM, he⟩ := exists_leastCost (hPr n hn) (fun e => min (U e) 2)
      rw [← hD] at he
      set S := M.filter fun e => 2 ≤ U e with hS
      -- the number of capped edges
      have hcard : (#S : ℝ) ≤ E U := by
        have h1 : D (fun e => min (U e) 1) ≤ ∑ e ∈ M, min (U e) 1 := leastCost_le hM
        have h3 : ∑ e ∈ M, min (U e) 1 ≤ ∑ e ∈ M, (min (U e) 2 - if 2 ≤ U e then 1 else 0) := by
          refine sum_le_sum fun e _ => ?_
          split_ifs with h
          · rw [min_eq_right h, min_eq_right (by linarith : (1:ℝ) ≤ U e)]; norm_num
          · rw [sub_zero]; exact min_le_min_left _ (by norm_num)
        rw [sum_sub_distrib, sum_boole, ← hS] at h3
        simp only [hE]
        rw [he]; linarith
      set F : (Sym2 (Fin n) → ℝ) → ℝ := fun V => ∑ e ∈ S, (V e - 2) with hF
      have hFm : Measurable F := Finset.measurable_sum _ fun e _ =>
        (measurable_pi_apply e).sub_const _
      have hle : ∀ᵐ V ∂costs n ν, ‖Δ (H (U, V))‖ₑ ^ p.toReal ≤ ‖F V‖ₑ ^ p.toReal := by
        filter_upwards [hV2] with V hV
        refine ENNReal.rpow_le_rpow ?_ hr0.le
        have hcap : (fun e => min (H (U, V) e) 2) = fun e => min (U e) 2 := by
          funext e
          simp only [hH, hg]
          split_ifs with h
          · rfl
          · rw [min_eq_right (hV e), min_eq_right (not_lt.1 h)]
        have hlow : D (fun e => min (U e) 2) ≤ D (H (U, V)) := by
          obtain ⟨M', hM', he'⟩ := exists_leastCost (hPr n hn) (H (U, V))
          rw [← hD] at he'
          rw [he', ← hcap]
          exact (leastCost_le hM').trans (sum_le_sum fun e _ => min_le_left _ _)
        have hup : D (H (U, V)) ≤ D (fun e => min (U e) 2) + F V := by
          have h1 : D (H (U, V)) ≤ ∑ e ∈ M, H (U, V) e := leastCost_le hM
          have h3 : ∑ e ∈ M, H (U, V) e
              = ∑ e ∈ M, (min (U e) 2 + if 2 ≤ U e then V e - 2 else 0) := by
            refine sum_congr rfl fun e _ => ?_
            simp only [hH, hg]
            by_cases h : U e < 2
            · rw [if_pos h, if_neg (not_le.2 h), add_zero, min_eq_left h.le]
            · rw [if_neg h, if_pos (not_lt.1 h), min_eq_right (not_lt.1 h)]; ring
          rw [h3, sum_add_distrib, ← sum_filter, ← hS, ← he] at h1
          exact h1
        have h0 : 0 ≤ Δ (H (U, V)) := by simp only [hΔ]; rw [hcap]; linarith
        have h4 : Δ (H (U, V)) ≤ F V := by simp only [hΔ]; rw [hcap]; linarith
        rw [Real.enorm_of_nonneg h0, Real.enorm_of_nonneg (h0.trans h4)]
        exact ENNReal.ofReal_le_ofReal h4
      have hFn : eLpNorm F p (costs n ν) ≤ K * ‖E U‖ₑ := by
        have h1 : F = ∑ e ∈ S, fun V : Sym2 (Fin n) → ℝ => V e - 2 := by
          funext V; simp [hF]
        have h3 : eLpNorm F p (costs n ν) ≤ ∑ e ∈ S, K := by
          rw [h1]
          refine (eLpNorm_sum_le hp1).trans (sum_le_sum fun e _ => le_of_eq ?_)
          exact eLpNorm_comp_measurePreserving
            (measurable_id.sub_const (2:ℝ)).aestronglyMeasurable (hVm e)
        refine h3.trans ?_
        rw [sum_const, nsmul_eq_mul, mul_comm]
        refine mul_le_mul' le_rfl ?_
        rw [Real.enorm_of_nonneg ((Nat.cast_nonneg _).trans hcard), ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard
      refine (lintegral_mono_ae hle).trans ?_
      have h5 := ENNReal.rpow_le_rpow hFn hr0.le
      rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hFm.aestronglyMeasurable,
        ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at h5
    have hΔHm : Measurable (Δ ∘ H) := hΔm.comp (hmp n).measurable
    rw [hΔH, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hΔHm.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hEm.aestronglyMeasurable]
    have h6 : ∫⁻ x, ‖(Δ ∘ H) x‖ₑ ^ p.toReal ∂((costs n ρ).prod (costs n ν))
        ≤ K ^ p.toReal * ∫⁻ U, ‖E U‖ₑ ^ p.toReal ∂costs n ρ := by
      rw [lintegral_prod _ (hΔHm.enorm.pow_const _).aemeasurable,
        ← lintegral_const_mul _ (hEm.enorm.pow_const _)]
      refine lintegral_mono fun U => ?_
      refine (hinner U).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    refine (ENNReal.rpow_le_rpow h6 (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  -- conclusion
  have hcm : ∀ (n : ℕ) (t : ℝ), Measurable fun z : Sym2 (Fin n) → ℝ =>
      (n:ℝ) ^ (1/s - 1) * leastCost (Pr n) (fun e => min (z e) t) - β := fun n t =>
    ((measurable_leastCost.comp (measurable_pi_iff.2 fun e =>
      (measurable_pi_apply e).min measurable_const)).const_mul _).sub_const _
  have h0 : Tendsto (fun n : ℕ => K * (eLpNorm (fun z => (n:ℝ) ^ (1/s - 1) *
        leastCost (Pr n) (fun e => min (z e) 2) - β) p (costs n ρ)
      + eLpNorm (fun z => (n:ℝ) ^ (1/s - 1) *
        leastCost (Pr n) (fun e => min (z e) 1) - β) p (costs n ρ))
      + eLpNorm (fun z => (n:ℝ) ^ (1/s - 1) *
        leastCost (Pr n) (fun e => min (z e) 2) - β) p (costs n ρ)) atTop (𝓝 0) := by
    have := (ENNReal.Tendsto.const_mul (a := K) (hA.add hB) (Or.inr hKtop)).add hA
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  set a : ℝ := (n:ℝ) ^ (1/s - 1) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have e1 : (fun z : Sym2 (Fin n) → ℝ => a * leastCost (Pr n) z - β)
      = (a • fun z => leastCost (Pr n) z - leastCost (Pr n) (fun e => min (z e) 2))
        + fun z => a * leastCost (Pr n) (fun e => min (z e) 2) - β := by
    funext z; simp; ring
  rw [e1]
  refine (eLpNorm_add_le hp1).trans (add_le_add ?_ le_rfl)
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg ha0]
  refine (mul_le_mul' le_rfl (hmain n hn)).trans ?_
  rw [← mul_assoc, mul_comm (ENNReal.ofReal a) K, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← Real.enorm_of_nonneg ha0, ← eLpNorm_const_smul]
  have e2 : (a • fun z : Sym2 (Fin n) → ℝ => leastCost (Pr n) (fun e => min (z e) 2)
        - leastCost (Pr n) (fun e => min (z e) 1))
      = (fun z => a * leastCost (Pr n) (fun e => min (z e) 2) - β)
        - fun z => a * leastCost (Pr n) (fun e => min (z e) 1) - β := by
    funext z; simp; ring
  rw [e2]
  exact eLpNorm_sub_le hp1

/-- **Theorem 1.** -/
theorem tourLimit : TourLimit := by
  intro s p ρ μ hs hp1 hp hρ hm hμ
  have := hρ.prob
  refine ⟨beta_pos (r := 2) (by norm_num) hs hμ, ?_⟩
  by_cases h2 : ρ (Set.Ici 2) = 0
  · exact bounded_limit hs hρ (Z := 2) (measure_mono_null Set.Ioi_subset_Ici_self h2) hμ hp1 hp
  have hb : ∀ t : ℝ, 0 < t → _ := fun t ht =>
    bounded_limit hs (isCostLaw_capped hρ ht) (capped_Ioi t ρ) hμ hp1 hp
  have hT : ∀ n : ℕ, Measurable (tourCost (n := n)) := fun _ => measurable_leastCost
  have hF : ∀ n : ℕ, Measurable (factorCost (n := n)) := fun _ => measurable_leastCost
  exact ⟨of_capped hρ h2 hp1 hp hm (fun _ => IsTour) (fun _ h => exists_tour h)
      (tendsto_capped hρ two_pos (D := fun _ => tourCost) hT (hb 2 two_pos).1)
      (tendsto_capped hρ one_pos (D := fun _ => tourCost) hT (hb 1 one_pos).1),
    of_capped hρ h2 hp1 hp hm (fun _ => IsTwoFactor)
      (fun _ h => (exists_tour h).imp fun _ h => h.isTwoFactor)
      (tendsto_capped hρ two_pos (D := fun _ => factorCost) hF (hb 2 two_pos).2)
      (tendsto_capped hρ one_pos (D := fun _ => factorCost) hF (hb 1 one_pos).2)⟩

/-! ## The hypotheses of Theorem 1 can be met -/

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

/-- A concrete instance: uniform costs, convergence in `L^1`. -/
example : ∃ μ : Measure ℝ, IsSolution 2 1 μ ∧ 0 < beta 1 μ ∧
    Tendsto (fun n : ℕ => eLpNorm (fun z => (n:ℝ) ^ (1/(1:ℝ) - 1) * tourCost z - beta 1 μ) 1
      (costs n (volume.restrict (Set.Icc (0:ℝ) 1)))) atTop (𝓝 0) := by
  obtain ⟨μ, hμ, -⟩ := (equationSolved 2 1 (by norm_num) one_pos).1
  have := isCostLaw_uniform.prob
  have hm : MemLp id 1 (volume.restrict (Set.Icc (0:ℝ) 1)) :=
    MemLp.of_bound aestronglyMeasurable_id 1 (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [id, Real.norm_of_nonneg hx.1]; exact hx.2)
  have h := tourLimit 1 1 _ μ one_pos le_rfl ENNReal.one_ne_top isCostLaw_uniform hm hμ
  exact ⟨μ, hμ, h.1, h.2.1⟩

end Tours
