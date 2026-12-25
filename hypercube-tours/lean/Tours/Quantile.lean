module

public import Tours.Basic

/-!
# The costs as functions of exponential variables

`ρ` is the law of `g(Y)` with `Y` exponential of rate one, `g` nondecreasing and
`g(y) ∼ y^{1/s}` as `y ↓ 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace Tours

variable {s : ℝ} {ρ : Measure ℝ}

/-- `g(y) = F^{-1}(1 - e^{-y})`. -/
noncomputable def gF (ρ : Measure ℝ) (y : ℝ) : ℝ :=
  sInf {x | 0 ≤ x ∧ 1 - Real.exp (-y) ≤ ρ.real (Iic x)}

lemma IsCostLaw.ae_nonneg (h : IsCostLaw s ρ) : ∀ᵐ z ∂ρ, 0 ≤ z := by
  rw [ae_iff]; simpa [Set.Iio] using h.nonneg

lemma gF_nonneg (y : ℝ) : 0 ≤ gF ρ y := Real.sInf_nonneg fun _ h => h.1

lemma gF_set_nonempty (h : IsCostLaw s ρ) (y : ℝ) :
    {x | 0 ≤ x ∧ 1 - Real.exp (-y) ≤ ρ.real (Iic x)}.Nonempty := by
  have := h.prob
  have h1 : Tendsto (fun x : ℝ => ρ.real (Iic x)) atTop (𝓝 1) := by
    have := tendsto_measure_Iic_atTop ρ
    rw [measure_univ] at this
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp this
  obtain ⟨x, hx, hx0⟩ := ((h1.eventually (lt_mem_nhds
    (show 1 - Real.exp (-y) < 1 by linarith [Real.exp_pos (-y)]))).and
    (eventually_ge_atTop 0)).exists
  exact ⟨x, hx0, hx.le⟩

/-- `g(y) ≤ x` if and only if `1 - e^{-y} ≤ F(x)`. -/
lemma gF_le_iff (h : IsCostLaw s ρ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    gF ρ y ≤ x ↔ 1 - Real.exp (-y) ≤ ρ.real (Iic x) := by
  have := h.prob
  have hne := gF_set_nonempty h y
  have hbd : BddBelow {x | 0 ≤ x ∧ 1 - Real.exp (-y) ≤ ρ.real (Iic x)} := ⟨0, fun _ h => h.1⟩
  constructor
  · intro hle
    refine ge_of_tendsto (x := 𝓝[>] x) (f := fun z => ρ.real (Iic z)) ?_ ?_
    · have h1 : Tendsto (fun z => ρ (Iic z)) (𝓝[>] x) (𝓝 (ρ (Iic x))) := by
        have h2 : Iic x = ⋂ z > x, Iic z := by
          ext y; simp only [mem_Iic, mem_iInter]
          exact ⟨fun h z hz => h.trans (le_of_lt hz), fun h => le_of_forall_gt_imp_ge_of_dense h⟩
        rw [h2]
        exact tendsto_measure_biInter_gt (fun z _ => measurableSet_Iic.nullMeasurableSet)
          (fun a b _ hab => Iic_subset_Iic.2 hab) ⟨x + 1, by linarith, measure_ne_top _ _⟩
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
    · filter_upwards [self_mem_nhdsWithin] with z (hz : x < z)
      obtain ⟨a, ha, haz⟩ := exists_lt_of_csInf_lt hne (hle.trans_lt hz)
      exact ha.2.trans (measureReal_mono (Iic_subset_Iic.2 haz.le))
  · intro hle; exact csInf_le hbd ⟨hx, hle⟩

lemma gF_mono (h : IsCostLaw s ρ) : Monotone (gF ρ) := by
  intro a b hab
  rw [gF_le_iff h (gF_nonneg b)]
  refine le_trans ?_ ((gF_le_iff h (gF_nonneg b) b).1 le_rfl)
  have := Real.exp_le_exp.2 (neg_le_neg hab)
  linarith

lemma exp_Iic {t : ℝ} (ht : 0 ≤ t) : (expMeasure 1).real (Iic t) = 1 - Real.exp (-t) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [← cdf_eq_real, cdf_expMeasure_eq one_pos, if_pos ht, one_mul]

lemma exp_ae_nonneg : ∀ᵐ y ∂expMeasure 1, 0 ≤ y := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
  rw [this]
  have h := gam_neg 1
  unfold gam at h; simpa [expMeasure] using h

/-- `ρ` is the law of `g(Y)`. -/
theorem map_gF (h : IsCostLaw s ρ) : (expMeasure 1).map (gF ρ) = ρ := by
  have := h.prob
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hm := (gF_mono h).measurable
  have hp : IsProbabilityMeasure ((expMeasure 1).map (gF ρ)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change ((expMeasure 1).map (gF ρ)).real _ = ρ.real _
  rw [map_measureReal_apply hm measurableSet_Iic]
  by_cases hx : 0 ≤ x
  · by_cases h1 : ρ.real (Iic x) = 1
    · have : gF ρ ⁻¹' Iic x = univ := by
        ext y
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        rw [gF_le_iff h hx, h1]; linarith [Real.exp_pos (-y)]
      rw [this, h1]; simp
    · have hlt : ρ.real (Iic x) < 1 := lt_of_le_of_ne measureReal_le_one h1
      have h0 : 0 ≤ ρ.real (Iic x) := measureReal_nonneg
      set t := -Real.log (1 - ρ.real (Iic x)) with ht
      have ht0 : 0 ≤ t := by
        rw [ht]; exact neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith))
      have : gF ρ ⁻¹' Iic x = Iic t := by
        ext y
        simp only [mem_preimage, mem_Iic]
        rw [gF_le_iff h hx, ht, le_neg, Real.log_le_iff_le_exp (by linarith)]
        constructor <;> intro <;> linarith
      rw [this, exp_Iic ht0, ht, neg_neg, Real.exp_log (by linarith)]; ring
  · have h1 : gF ρ ⁻¹' Iic x = ∅ := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact (not_le.1 hx).trans_le (gF_nonneg y)
    have h2 : ρ (Iic x) = 0 :=
      measure_mono_null (fun z (hz : z ≤ x) => hz.trans_lt (not_le.1 hx)) h.nonneg
    rw [h1, measureReal_def (μ := ρ), h2]; simp

/-- `F(x) ≤ (1+ε) x^s` and `F(x) ≥ (1-ε) x^s` near zero. -/
lemma IsCostLaw.near_zero (h : IsCostLaw s ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x, 0 < x → x < x₀ →
      (1 - ε) * x ^ s ≤ ρ.real (Iic x) ∧ ρ.real (Iic x) ≤ (1 + ε) * x ^ s := by
  have h1 := h.zero.eventually (Ioo_mem_nhds (show 1 - ε < 1 by linarith)
    (show (1:ℝ) < 1 + ε by linarith))
  obtain ⟨x₀, hx₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  refine ⟨x₀, hx₀, fun x hx hxx => ?_⟩
  have h2 := hsub ⟨hx, hxx⟩
  have hpos : 0 < x ^ s := Real.rpow_pos_of_pos hx _
  exact ⟨((lt_div_iff₀ hpos).1 h2.1).le, ((div_lt_iff₀ hpos).1 h2.2).le⟩

/-- `g(y) / y^{1/s} → 1`. -/
theorem gF_asymp (hs : 0 < s) (h : IsCostLaw s ρ) :
    Tendsto (fun y => gF ρ y / y ^ (1/s)) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_order]
  have hs' : (1/s) * s = 1 := by field_simp
  have hxs : ∀ δ y : ℝ, 0 ≤ δ → 0 < y → (δ * y ^ (1/s)) ^ s = δ ^ s * y := by
    intro δ y hδ hy
    rw [Real.mul_rpow hδ (by positivity), ← Real.rpow_mul hy.le, hs', Real.rpow_one]
  have hsmall : ∀ δ x₀ : ℝ, 0 < x₀ → ∀ᶠ y : ℝ in 𝓝[>] 0, δ * y ^ (1/s) < x₀ := by
    intro δ x₀ hx₀
    have h1 : Tendsto (fun y : ℝ => δ * y ^ (1/s)) (𝓝[>] 0) (𝓝 (δ * 0 ^ (1/s))) :=
      ((Real.continuousAt_rpow_const 0 (1/s) (Or.inr (by positivity))).tendsto.const_mul
        δ).mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow (by positivity), mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hx₀)
  constructor
  · intro a ha
    -- lower bound
    set δ := max a (1/2) with hδ
    have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hδ1 : δ < 1 := max_lt ha (by norm_num)
    have hδs : δ ^ s < 1 := Real.rpow_lt_one hδ0.le hδ1 hs
    have hδs0 : 0 < δ ^ s := by positivity
    obtain ⟨x₀, hx₀, hF⟩ := h.near_zero (ε := (1 - δ^s)/2) (by linarith)
    have hc : (1 + (1 - δ^s)/2) * δ^s < 1 := by nlinarith
    -- `1 - e^{-y} ≥ y (1 - y)`
    have h2 : ∀ᶠ y : ℝ in 𝓝[>] 0, (1 + (1 - δ^s)/2) * δ^s < 1 - y := by
      have : Tendsto (fun y : ℝ => 1 - y) (𝓝[>] 0) (𝓝 (1 - 0)) :=
        (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      exact this.eventually (lt_mem_nhds (by simpa using hc))
    filter_upwards [hsmall δ x₀ hx₀, self_mem_nhdsWithin, h2] with y h3 (hy : 0 < y) h4
    have hyp : 0 < y ^ (1/s) := by positivity
    refine lt_of_le_of_lt (le_max_left a (1/2)) ?_
    rw [lt_div_iff₀ hyp]
    by_contra hc'
    rw [not_lt, gF_le_iff h (by positivity)] at hc'
    have h5 := (hF _ (by positivity) h3).2
    rw [hxs δ y hδ0.le hy] at h5
    have h6 : y * (1 - y) ≤ 1 - Real.exp (-y) := by
      have h7 : Real.exp (-y) * (1 + y) ≤ 1 := by
        have := Real.add_one_le_exp y
        calc _ ≤ Real.exp (-y) * Real.exp y := by gcongr; linarith
          _ = 1 := by rw [← Real.exp_add]; simp
      have h8 := Real.exp_pos (-y)
      nlinarith [mul_pos hy hy]
    nlinarith
  · intro b hb
    set ε := (1 - (b ^ s)⁻¹) with hε
    have hbs : 1 < b ^ s := Real.one_lt_rpow hb hs
    have hε0 : 0 < ε := sub_pos.2 (inv_lt_one_of_one_lt₀ hbs)
    -- take `δ` strictly between
    set δ := (1 + b) / 2 with hδ
    have hδ1 : 1 < δ := by rw [hδ]; linarith
    have hδb : δ < b := by rw [hδ]; linarith
    have hδs : 1 < δ ^ s := Real.one_lt_rpow hδ1 hs
    obtain ⟨x₀, hx₀, hF⟩ := h.near_zero (ε := 1 - (δ^s)⁻¹)
      (sub_pos.2 (inv_lt_one_of_one_lt₀ hδs))
    filter_upwards [hsmall δ x₀ hx₀, self_mem_nhdsWithin] with y h3 (hy : 0 < y)
    have hyp : 0 < y ^ (1/s) := by positivity
    rw [div_lt_iff₀ hyp]
    refine lt_of_le_of_lt (b := δ * y ^ (1/s)) ?_ (by gcongr)
    rw [gF_le_iff h (by positivity)]
    have h5 := (hF _ (by positivity) h3).1
    rw [hxs δ y (by linarith) hy, sub_sub_cancel, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul] at h5
    linarith [Real.add_one_le_exp (-y)]

/-- The rescaled cost law: the law of `d^{1/s} Z`. -/
noncomputable def rsc (s : ℝ) (ρ : Measure ℝ) (d : ℕ) : Measure ℝ :=
  ρ.map fun z => (d:ℝ) ^ (1/s) * z

lemma measurable_scale (s : ℝ) (d : ℕ) : Measurable fun z : ℝ => (d:ℝ) ^ (1/s) * z := by fun_prop

lemma isProb_rsc (h : IsCostLaw s ρ) (d : ℕ) : IsProbabilityMeasure (rsc s ρ d) := by
  have := h.prob
  exact ⟨by unfold rsc; rw [Measure.map_apply (measurable_scale s d) MeasurableSet.univ]; simp⟩

/-- The rescaled quantile function converges. -/
lemma tendsto_scaled (hs : 0 < s) (h : IsCostLaw s ρ) {v : ℝ} (hv : 0 < v) :
    Tendsto (fun d : ℕ => (d:ℝ) ^ (1/s) * gF ρ (v / d)) atTop (𝓝 (v ^ (1/s))) := by
  have h1 : Tendsto (fun d : ℕ => v / (d:ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat v, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with d hd
    have : (0:ℝ) < d := by exact_mod_cast hd
    exact div_pos hv this
  have h2 := ((gF_asymp hs h).comp h1).mul_const (v ^ (1/s))
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  simp only [Function.comp_apply]
  rw [Real.div_rpow hv.le hd'.le]
  have : v ^ (1/s) ≠ 0 := by positivity
  have : (d:ℝ) ^ (1/s) ≠ 0 := by positivity
  field_simp

/-- A linear bound on the mass near zero, uniformly in the scale. -/
lemma rsc_mass (hs : 0 < s) (h : IsCostLaw s ρ) : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (x : ℝ), 0 < d →
    0 ≤ x → (rsc s ρ d).real (Iic x) ≤ C * x ^ s / d := by
  have := h.prob
  obtain ⟨x₀, hx₀, hF⟩ := h.near_zero one_pos
  have hx₀s : 0 < x₀ ^ s := by positivity
  refine ⟨2 + (x₀ ^ s)⁻¹, by positivity, fun d x hd hx => ?_⟩
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hds : 0 < (d:ℝ) ^ (1/s) := by positivity
  unfold rsc
  rw [map_measureReal_apply (measurable_scale s d) measurableSet_Iic]
  have e1 : (fun z : ℝ => (d:ℝ) ^ (1/s) * z) ⁻¹' Iic x = Iic (x / (d:ℝ) ^ (1/s)) := by
    ext z; simp only [mem_preimage, mem_Iic]; rw [le_div_iff₀ hds, mul_comm]
  rw [e1]
  set y := x / (d:ℝ) ^ (1/s) with hy
  have hy0 : 0 ≤ y := by positivity
  have hys : y ^ s = x ^ s / d := by
    rw [hy, Real.div_rpow hx hds.le, ← Real.rpow_mul hd'.le, one_div_mul_cancel hs.ne',
      Real.rpow_one]
  rw [mul_div_assoc, ← hys]
  have key : ∀ y : ℝ, 0 < y → ρ.real (Iic y) ≤ (2 + (x₀ ^ s)⁻¹) * y ^ s := by
    intro y hy
    by_cases hc : y < x₀
    · refine (hF y hy hc).2.trans ?_
      have : 0 ≤ (x₀ ^ s)⁻¹ := by positivity
      have h2 : 0 ≤ y ^ s := by positivity
      nlinarith
    · rw [not_lt] at hc
      refine measureReal_le_one.trans ?_
      have h1 : 1 ≤ (x₀ ^ s)⁻¹ * y ^ s := by
        rw [inv_mul_eq_div, one_le_div hx₀s]; exact Real.rpow_le_rpow hx₀.le hc hs.le
      have h2 : 0 ≤ y ^ s := by positivity
      nlinarith
  rcases hy0.eq_or_lt with h0 | h0
  · rw [← h0]
    refine ge_of_tendsto (x := 𝓝[>] (0:ℝ)) (f := fun z => (2 + (x₀ ^ s)⁻¹) * z ^ s) ?_ ?_
    · exact ((Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto.const_mul _).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      exact (measureReal_mono (Iic_subset_Iic.2 hz.le)).trans (key z hz)
  · exact key y h0

lemma rsc_ae_nonneg (h : IsCostLaw s ρ) (d : ℕ) : ∀ᵐ z ∂rsc s ρ d, 0 ≤ z := by
  unfold rsc
  rw [ae_map_iff (measurable_scale s d).aemeasurable (measurableSet_le (f := fun _ : ℝ => (0:ℝ)) (g := fun z => z)
    measurable_const measurable_id)]
  filter_upwards [h.ae_nonneg] with z hz; positivity

/-! ## The limit of the rescaled costs -/

/-- `∫_0^c φ(w) s w^{s-1} dw`, in the variable `v = w^s`. -/
noncomputable def Phi (s : ℝ) (φ : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ v in Ioi (0:ℝ), (Iio c).indicator φ (v ^ (1/s))

/-- Change of variables: the expectation of a function of the rescaled cost. -/
lemma integral_rsc (h : IsCostLaw s ρ) {d : ℕ} (hd : 0 < d) {f : ℝ → ℝ} (hf : Measurable f) :
    (d:ℝ) * ∫ w, f w ∂rsc s ρ d
      = ∫ v in Ioi (0:ℝ), Real.exp (-(v/d)) * f ((d:ℝ) ^ (1/s) * gF ρ (v/d)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hg := (gF_mono h).measurable
  unfold rsc
  rw [integral_map (measurable_scale s d).aemeasurable hf.aestronglyMeasurable]
  conv_lhs => rw [← map_gF h]
  rw [integral_map (f := fun z => f ((d:ℝ) ^ (1/s) * z)) hg.aemeasurable
    (hf.comp (measurable_scale s d)).aestronglyMeasurable]
  have hexp : ∀ F : ℝ → ℝ, Measurable F →
      ∫ y, F y ∂expMeasure 1 = ∫ y in Ioi (0:ℝ), Real.exp (-y) * F y := by
    intro F hF
    have e0 : expMeasure 1 = (volume.restrict (Ioi (0:ℝ))).withDensity
        (fun y => ENNReal.ofReal (Real.exp (-y))) := by
      refine Measure.ext_of_lintegral _ fun G hG => ?_
      have h1 := lintegral_gam (r := 1) le_rfl G hG
      have h2 : gam 1 = expMeasure 1 := by simp [gam, expMeasure]
      rw [h2] at h1
      rw [h1, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hG]
      simp [pr]
    rw [e0, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [hexp (fun y => f ((d:ℝ) ^ (1/s) * gF ρ y)) (hf.comp ((measurable_scale s d).comp hg))]
  have := integral_comp_mul_left_Ioi (fun y => Real.exp (-y) * f ((d:ℝ) ^ (1/s) * gF ρ y)) 0
    (inv_pos.2 hd')
  simp only [mul_zero, inv_inv, smul_eq_mul] at this
  rw [← this]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [div_eq_inv_mul]

/-- **Local convergence of the costs**: `d E[φ(W); W < c_d] → ∫_0^c φ(w) s w^{s-1} dw`. -/
theorem tendsto_edge (hs : 0 < s) (h : IsCostLaw s ρ) {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ : ContinuousOn φ (Ici 0)) {K B : ℝ} (hB : ∀ x, 0 ≤ x → x ≤ K → |φ x| ≤ B)
    {S : ℕ → Set ℝ} {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) (hcK : ∀ n, c n ≤ K)
    (hS : ∀ n, S n = Iio (c n) ∨ S n = Iic (c n)) :
    Tendsto (fun d : ℕ => (d:ℝ) * ∫ w, (S d).indicator φ w ∂rsc s ρ d) atTop
      (𝓝 (Phi s φ c₀)) := by
  have hSm : ∀ n, MeasurableSet (S n) := fun n => by
    rcases hS n with h | h <;> rw [h]; exacts [measurableSet_Iio, measurableSet_Iic]
  have hSK : ∀ n, ∀ x ∈ S n, x ≤ K := fun n x hx => by
    rcases hS n with h | h <;> rw [h] at hx
    · exact (le_of_lt hx).trans (hcK n)
    · exact le_trans hx (hcK n)
  have hg := (gF_mono h).measurable
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  -- `W_d(v) ≤ K` forces `v ≤ V`
  obtain ⟨C, hC, hmass⟩ := rsc_mass hs h
  set V : ℝ := 1 + 2 * (C * (max K 0) ^ s) with hV
  have hB0 : 0 ≤ |B| := abs_nonneg _
  have hdom : ∀ᶠ d : ℕ in atTop, ∀ v : ℝ, 0 < v → (d:ℝ) ^ (1/s) * gF ρ (v/d) ≤ K → v ≤ V := by
    filter_upwards [eventually_gt_atTop ⌈2 * (C * (max K 0) ^ s)⌉₊, eventually_gt_atTop 0]
      with d hd hd0 v hv hle
    have hd' : (0:ℝ) < d := by exact_mod_cast hd0
    have hds : 0 < (d:ℝ) ^ (1/s) := by positivity
    have hle' : gF ρ (v/d) ≤ max K 0 / (d:ℝ) ^ (1/s) := by
      rw [le_div_iff₀ hds, mul_comm]; exact hle.trans (le_max_left _ _)
    rw [gF_le_iff h (by positivity)] at hle'
    have h1 := hmass d (max K 0) hd0 hK0
    unfold rsc at h1
    rw [map_measureReal_apply (measurable_scale s d) measurableSet_Iic] at h1
    have e1 : (fun z : ℝ => (d:ℝ) ^ (1/s) * z) ⁻¹' Iic (max K 0)
        = Iic (max K 0 / (d:ℝ) ^ (1/s)) := by
      ext z; simp only [mem_preimage, mem_Iic]; rw [le_div_iff₀ hds, mul_comm]
    rw [e1] at h1
    -- `1 - e^{-y} ≤ 1/2` gives `y ≤ 2 (1 - e^{-y})`
    set P := C * (max K 0) ^ s with hP
    have hP0 : 0 ≤ P := by positivity
    have h2 : 2 * P < d := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hd)
    have h3 : 1 - Real.exp (-(v/d)) ≤ P / d := hle'.trans h1
    have h4 : P / d < 1/2 := by rw [div_lt_iff₀ hd']; linarith
    set y := v / d with hy
    have hy0 : 0 < y := by positivity
    have h5 : y ≤ 2 * (P/d) := by
      by_contra hcon
      rw [not_le] at hcon
      have h6 : Real.exp (-y) < Real.exp (-(2 * (P/d))) := Real.exp_lt_exp.2 (by linarith)
      have h7 : Real.exp (-(2 * (P/d))) ≤ 1 - P/d := by
        have h8 : 0 ≤ P / d := by positivity
        have h9 := Real.add_one_le_exp (2 * (P/d))
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
        refine le_trans ?_ h9
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      linarith
    have : v = y * d := by rw [hy]; field_simp
    rw [this, hV]
    calc y * d ≤ 2 * (P/d) * d := by gcongr
      _ = 2 * P := by field_simp
      _ ≤ _ := by linarith
  have e0 : ∀ᶠ d : ℕ in atTop, ∫ v in Ioi (0:ℝ),
      Real.exp (-(v/d)) * (S d).indicator φ ((d:ℝ) ^ (1/s) * gF ρ (v/d))
      = (d:ℝ) * ∫ w, (S d).indicator φ w ∂rsc s ρ d := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    exact (integral_rsc h hd (hφm.indicator (hSm d))).symm
  refine Tendsto.congr' e0 ?_
  refine tendsto_integral_filter_of_dominated_convergence ((Iic V).indicator fun _ => |B|)
    (Eventually.of_forall fun d => ?_) ?_ ?_ ?_
  · refine (Measurable.mul (by fun_prop) ((hφm.indicator (hSm d)).comp ?_)).aestronglyMeasurable
    exact (measurable_scale s d).comp (hg.comp (by fun_prop))
  · filter_upwards [hdom] with d hd
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v (hv : 0 < v) => ?_)
    have hW0 : 0 ≤ (d:ℝ) ^ (1/s) * gF ρ (v/d) := mul_nonneg (by positivity) (gF_nonneg _)
    by_cases hW : (d:ℝ) ^ (1/s) * gF ρ (v/d) ∈ S d
    · rw [indicator_of_mem hW, indicator_of_mem (hd v hv (hSK d _ hW)), Real.norm_eq_abs,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (-(v/d)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ v / d := by positivity
        linarith)
      calc _ ≤ 1 * |B| := by
            exact mul_le_mul h1 ((hB _ hW0 (hSK d _ hW)).trans (le_abs_self B)) (abs_nonneg _)
              zero_le_one
        _ = _ := one_mul _
    · rw [indicator_of_notMem hW, mul_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => hB0) _
  · rw [integrable_indicator_iff measurableSet_Iic]
    refine (integrableOn_const (by
      rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]
      exact (measure_Ioc_lt_top).ne))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    have hne : ∀ᵐ v : ℝ, v ≠ (max c₀ 0) ^ s := by
      rw [ae_iff]; simp
    filter_upwards [hne] with v hv (hv0 : 0 < v)
    have hvs : 0 < v ^ (1/s) := by positivity
    have hvc : v ^ (1/s) ≠ c₀ := by
      intro hc
      apply hv
      rw [← hc, max_eq_left hvs.le, ← Real.rpow_mul hv0.le, one_div_mul_cancel hs.ne',
        Real.rpow_one]
    have h1 := tendsto_scaled hs h hv0
    have h2 : Tendsto (fun d : ℕ => Real.exp (-(v/d))) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto _).comp
        (tendsto_const_div_atTop_nhds_zero_nat v).neg
      rw [neg_zero, Real.exp_zero] at this
      exact this
    have h3 : Tendsto (fun d : ℕ => (S d).indicator φ ((d:ℝ) ^ (1/s) * gF ρ (v/d))) atTop
        (𝓝 ((Iio c₀).indicator φ (v ^ (1/s)))) := by
      have hφc : Tendsto (fun d : ℕ => φ ((d:ℝ) ^ (1/s) * gF ρ (v/d))) atTop
          (𝓝 (φ (v ^ (1/s)))) :=
        ((hφ.continuousAt (Ici_mem_nhds hvs)).tendsto).comp h1
      rcases lt_or_gt_of_ne hvc with hlt | hgt
      · rw [indicator_of_mem (show v ^ (1/s) ∈ Iio c₀ from hlt)]
        refine hφc.congr' ?_
        filter_upwards [h1.eventually_lt hc hlt] with d hd
        rw [indicator_of_mem]
        rcases hS d with h | h <;> rw [h]; exacts [hd, hd.le]
      · rw [indicator_of_notMem (show v ^ (1/s) ∉ Iio c₀ from not_lt.2 hgt.le)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hc.eventually_lt h1 hgt] with d hd
        rw [indicator_of_notMem]
        rcases hS d with h | h <;> rw [h]; exacts [not_lt.2 hd.le, not_le.2 hd]
    simpa using h2.mul h3

end Tours
