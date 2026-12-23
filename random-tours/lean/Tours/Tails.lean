module

public import Tours.Cutoff

/-!
# Uniform bounds (Lemma 3.1)

All solutions, with or without cutoff, are represented as nondecreasing functions of the
Gamma variable, and bounded by one function of it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace Tours

variable {r : ℕ} {s : ℝ}

/-- What the bounds use: `A_u(u(t)) ≤ t`, with equality where `u(t) < 0`. -/
structure Sub (r : ℕ) (s : ℝ) (u : ℝ → ℝ) : Prop where
  meas : Measurable u
  mono : MonotoneOn u (Set.Ioi 0)
  int : ∀ x, Integrable (fun t => ppow s (x + u t)) (gam r)
  le : ∀ᵐ t ∂gam r, Au r s u (u t) ≤ t
  eq : ∀ᵐ t ∂gam r, u t < 0 → Au r s u (u t) = t

lemma indicator_const_le {α : Type*} {S : Set α} {c b : ℝ} {t : α} (h : t ∈ S → c ≤ b)
    (hb : 0 ≤ b) : S.indicator (fun _ => c) t ≤ b := by
  by_cases ht : t ∈ S
  · rw [Set.indicator_of_mem ht]; exact h ht
  · rw [Set.indicator_of_notMem ht]; exact hb

lemma integral_tail_gam (hr1 : 1 ≤ r) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun t => (Set.Ici a).indicator (fun t => t) t) (gam r) ∧
    ∫ t, (Set.Ici a).indicator (fun t => t) t ∂gam r = r * hr (r + 1) a := by
  have := isProb_gam (r := r + 1) (by omega)
  have hi := (integrable_id_gam hr1).indicator (measurableSet_Ici (a := a))
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae _ hi.aestronglyMeasurable]
  · have h1 : ∀ t : ℝ, ENNReal.ofReal ((Set.Ici a).indicator (fun t => t) t)
        = ENNReal.ofReal t * (Set.Ici a).indicator 1 t := by
      intro t; by_cases h : t ∈ Set.Ici a <;> simp [h]
    simp_rw [h1]
    rw [lintegral_mul_gam hr1 _ (measurable_one.indicator measurableSet_Ici),
      lintegral_indicator_one measurableSet_Ici, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ← gam_Ici (by omega) ha]; rfl
  · refine ae_of_all _ fun t => ?_
    exact Set.indicator_nonneg (fun t (ht : a ≤ t) => ha.trans ht) t

/-- `P(u ≥ 0)` is bounded below, uniformly. -/
lemma exists_c0 (hr1 : 1 ≤ r) (hs : 0 < s) : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
    ∀ u, Sub r s u → c₀ ≤ (gam r).real {t | 0 ≤ u t} := by
  have := isProb_gam hr1
  -- the median of the Gamma law
  obtain ⟨θ, hθ0, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ hr r θ = 1 / 2 := by
    obtain ⟨b, hb, hb0⟩ := (((tendsto_hr_atTop r).eventually (gt_mem_nhds
      (show (0:ℝ) < 1/2 by norm_num))).and (eventually_ge_atTop 0)).exists
    obtain ⟨θ, hθ, h⟩ := intermediate_value_Icc' hb0 (continuous_hr r).continuousOn
      (show (1/2 : ℝ) ∈ Set.Icc (hr r b) (hr r 0) by
        rw [hr_zero hr1]; exact ⟨hb.le, by norm_num⟩)
    refine ⟨θ, lt_of_le_of_ne hθ.1 fun h0 => ?_, h⟩
    rw [← h0, hr_zero hr1] at h; norm_num at h
  obtain ⟨K, hK, hK0⟩ : ∃ K : ℝ, r * hr (r + 1) K < θ / 8 ∧ 0 < K := by
    have h1 := (tendsto_hr_atTop (r + 1)).const_mul (r : ℝ)
    rw [mul_zero] at h1
    exact ((h1.eventually (gt_mem_nhds (show (0:ℝ) < θ/8 by positivity))).and
      (eventually_gt_atTop 0)).exists
  refine ⟨min (1/2) (θ / (8 * K)), by positivity, (min_le_left _ _).trans (by norm_num),
    fun u hu => ?_⟩
  -- a good point `t₁` in `(θ/2, θ)`
  have hpos : gam r (Set.Ioo (θ/2) θ) ≠ 0 := by
    intro h0
    have h1 : (gam r).real (Set.Ici (θ/2)) ≤ (gam r).real (Set.Ici θ) := by
      have hsub : Set.Ici (θ/2) ⊆ ({θ/2} ∪ Set.Ioo (θ/2) θ) ∪ Set.Ici θ := by
        intro x (hx : θ/2 ≤ x)
        rcases hx.eq_or_lt with h | h
        · left; left; exact h.symm
        · by_cases h' : x < θ
          · left; right; exact ⟨h, h'⟩
          · right; exact not_lt.1 h'
      refine ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono hsub).trans ?_)
      refine (measure_union_le _ _).trans ?_
      have : gam r ({θ/2} ∪ Set.Ioo (θ/2) θ) = 0 :=
        measure_union_null (gam_singleton r _) h0
      rw [this, zero_add]
    rw [gam_Ici hr1 (by positivity), gam_Ici hr1 hθ0.le] at h1
    exact absurd h1 (not_le.2 (strictAntiOn_hr hr1 (Set.mem_Ici.2 (by positivity))
      (Set.mem_Ici.2 hθ0.le) (by linarith)))
  obtain ⟨t₁, ht₁, h₁⟩ : ∃ t₁ ∈ Set.Ioo (θ/2) θ, (u t₁ < 0 → Au r s u (u t₁) = t₁) := by
    by_contra hcon
    push Not at hcon
    refine hpos (measure_mono_null (fun t ht => ?_) (ae_iff.1 hu.eq))
    obtain ⟨h1, h2⟩ := hcon t ht
    exact fun h => h2 (h h1)
  have ht₁0 : 0 < t₁ := by linarith [ht₁.1]
  have hhalf : ∀ m, m ≤ u t₁ → 1/2 ≤ (gam r).real {t | m ≤ u t} := by
    intro m hm
    rw [← hθ, ← gam_Ici hr1 hθ0.le]
    refine measureReal_mono fun t (ht : θ ≤ t) => hm.trans (hu.mono ht₁0 ?_ ?_)
    · exact Set.mem_Ioi.2 (hθ0.trans_le ht)
    · exact ht₁.2.le.trans ht
  by_cases hm : 0 ≤ u t₁
  · exact (min_le_left _ _).trans (hhalf 0 hm)
  rw [not_le] at hm
  refine (min_le_right _ _).trans ?_
  have hA := h₁ hm
  set m := u t₁ with hmdef
  set S := {t | 0 ≤ u t} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const hu.meas
  -- the pointwise bound
  have hpt : ∀ᵐ t ∂gam r, ppow s (m + u t)
      ≤ 2 * (K * S.indicator 1 t + (Set.Ici K).indicator (fun t => t) t) := by
    filter_upwards [hu.le, gam_ae_nonneg r] with t ht ht0
    have hr0 : 0 ≤ (Set.Ici K).indicator (fun t : ℝ => t) t :=
      Set.indicator_nonneg (fun t (h : K ≤ t) => hK0.le.trans h) t
    by_cases h : 0 < m + u t
    · have hS' : t ∈ S := by change 0 ≤ u t; linarith
      have h1 : 1 / 2 * ppow s (m + u t) ≤ Au r s u (u t) := by
        calc 1/2 * ppow s (m + u t) ≤ (gam r).real {t' | m ≤ u t'} * ppow s (m + u t) :=
              mul_le_mul_of_nonneg_right (hhalf m le_rfl) (ppow_nonneg _ _)
          _ = ∫ t', {t' | m ≤ u t'}.indicator (fun _ => ppow s (m + u t)) t' ∂gam r := by
              rw [integral_indicator_const _ (measurableSet_le measurable_const hu.meas),
                smul_eq_mul]
          _ ≤ _ := by
              refine integral_mono ((integrable_const _).indicator
                (measurableSet_le measurable_const hu.meas)) (hu.int _) fun t' => ?_
              refine indicator_const_le (fun (h' : m ≤ u t') => ?_) (ppow_nonneg _ _)
              exact ppow_mono hs (by linarith)
      have h2 : t ≤ K * S.indicator 1 t + (Set.Ici K).indicator (fun t => t) t := by
        rw [Set.indicator_of_mem hS']
        by_cases h3 : K ≤ t
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 h3)]
          simp only [Pi.one_apply]; linarith
        · simp only [Pi.one_apply]; linarith
      linarith
    · rw [ppow_of_nonpos hs (not_lt.1 h)]
      have : 0 ≤ K * S.indicator (1 : ℝ → ℝ) t :=
        mul_nonneg hK0.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      positivity
  obtain ⟨hi, he⟩ := integral_tail_gam hr1 hK0.le
  have hi1 : Integrable (fun t => S.indicator (1 : ℝ → ℝ) t) (gam r) :=
    (integrable_const 1).indicator hSm
  have h3 := integral_mono_ae (hu.int m) (((hi1.const_mul K).add hi).const_mul 2) hpt
  rw [integral_const_mul] at h3
  have h4 : ∫ t, ((fun t => K * S.indicator (1 : ℝ → ℝ) t) +
      fun t => (Set.Ici K).indicator (fun t => t) t) t ∂gam r
      = K * (gam r).real S + r * hr (r+1) K := by
    rw [integral_add' (hi1.const_mul K) hi, he, integral_const_mul]
    congr 2
    exact integral_indicator_one hSm
  rw [h4] at h3
  change Au r s u m ≤ _ at h3
  rw [hA] at h3
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht₁.1]

/-- The upper bound: `u(t) ≤ (t/c₀)^{1/s}`. -/
lemma Sub.upper (hr1 : 1 ≤ r) (hs : 0 < s) {u : ℝ → ℝ} (hu : Sub r s u) {c₀ : ℝ} (hc : 0 < c₀)
    (h : c₀ ≤ (gam r).real {t | 0 ≤ u t}) : ∀ᵐ t ∂gam r, ppow s (u t) ≤ t / c₀ := by
  have := isProb_gam hr1
  filter_upwards [hu.le, gam_ae_nonneg r] with t ht ht0
  rw [le_div_iff₀ hc]
  refine le_trans ?_ ht
  calc ppow s (u t) * c₀ ≤ (gam r).real {t' | 0 ≤ u t'} * ppow s (u t) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right h (ppow_nonneg _ _)
    _ = ∫ t', {t' | 0 ≤ u t'}.indicator (fun _ => ppow s (u t)) t' ∂gam r := by
        rw [integral_indicator_const _ (measurableSet_le measurable_const hu.meas), smul_eq_mul]
    _ ≤ _ := by
        refine integral_mono ((integrable_const _).indicator
          (measurableSet_le measurable_const hu.meas)) (hu.int _) fun t' => ?_
        refine indicator_const_le (fun (h' : 0 ≤ u t') => ?_) (ppow_nonneg _ _)
        exact ppow_mono hs (by linarith)

/-- `A_u(-x) ≤ (r/c₀) h_{r+1}(c₀ x^s)`. -/
lemma Sub.lower (hr1 : 1 ≤ r) (hs : 0 < s) {u : ℝ → ℝ} (hu : Sub r s u) {c₀ : ℝ} (hc : 0 < c₀)
    (h : c₀ ≤ (gam r).real {t | 0 ≤ u t}) {x : ℝ} (hx : 0 ≤ x) :
    Au r s u (-x) ≤ r / c₀ * hr (r + 1) (c₀ * x ^ s) := by
  obtain ⟨hi, he⟩ := integral_tail_gam hr1 (a := c₀ * x ^ s) (by positivity)
  have h1 : Au r s u (-x)
      ≤ ∫ t, 1 / c₀ * (Set.Ici (c₀ * x ^ s)).indicator (fun t => t) t ∂gam r := by
    refine integral_mono_ae (hu.int _) (hi.const_mul _) ?_
    filter_upwards [hu.upper hr1 hs hc h] with t ht
    have hpos : 0 ≤ 1 / c₀ * (Set.Ici (c₀ * x ^ s)).indicator (fun t : ℝ => t) t :=
      mul_nonneg (by positivity) (Set.indicator_nonneg
        (fun t (h : c₀ * x ^ s ≤ t) => le_trans (by positivity) h) t)
    by_cases h2 : 0 < -x + u t
    · have h3 : x ^ s ≤ ppow s (u t) := by
        rw [← ppow_of_nonneg hx]; exact ppow_mono hs (by linarith)
      have h4 : t ∈ Set.Ici (c₀ * x ^ s) := by
        have := h3.trans ht
        rw [le_div_iff₀ hc] at this
        change c₀ * x ^ s ≤ t; linarith
      rw [Set.indicator_of_mem h4]
      calc ppow s (-x + u t) ≤ ppow s (u t) := ppow_mono hs (by linarith)
        _ ≤ t / c₀ := ht
        _ = _ := by ring
    · rw [ppow_of_nonpos hs (not_lt.1 h2)]; exact hpos
  rw [integral_const_mul, he] at h1
  calc _ ≤ _ := h1
    _ = _ := by ring

lemma integrable_rpow_gam (hr1 : 1 ≤ r) {a : ℝ} (ha : -1 < a) :
    Integrable (fun t : ℝ => t ^ a) (gam r) := by
  have hm : Measurable fun t : ℝ => t ^ a := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((gam_ae_nonneg r).mono fun t ht => Real.rpow_nonneg ht _),
    lintegral_gam hr1 _ hm.ennreal_ofReal]
  have h1 := (Real.GammaIntegral_convergent (s := r + a) (by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr1
    linarith)).const_mul (1 / ((r-1).factorial : ℝ))
  have h2 := (hasFiniteIntegral_iff_ofReal ?_).1 h1.2
  · refine lt_of_le_of_lt (le_of_eq ?_) h2
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [← ENNReal.ofReal_mul (pr_nonneg r ht.le)]
    congr 1
    unfold pr
    have h3 : t ^ ((r:ℝ) + a - 1) = t ^ (r - 1) * t ^ a := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht, Nat.cast_sub hr1]
      congr 1; push_cast; ring
    rw [h3]; ring
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) => ?_)
    have := Real.rpow_pos_of_pos ht (r + a - 1)
    simp only [Pi.zero_apply]; positivity

/-- **Lemma 3.1** in the form used below: one function bounds all solutions. -/
theorem exists_dom (hr1 : 1 ≤ r) (hs : 0 < s) {p : ℝ} (hp : 0 < p) : ∃ K : ℝ → ℝ,
    Measurable K ∧ (∀ t, 1 ≤ K t) ∧ Integrable (fun t => K t ^ p) (gam r) ∧
    ∀ u, Sub r s u → ∀ᵐ t ∂gam r, |u t| ≤ K t := by
  have := isProb_gam hr1
  obtain ⟨c₀, hc, hc1, hc0⟩ := exists_c0 hr1 hs
  -- the lower tail in the form `A_u(-x) ≤ C e^{-c x^s}`, then a power
  set q : ℝ := s / (2 * p) with hq
  have hq0 : 0 < q := by positivity
  set C : ℝ := r / c₀ * ((r + 1 : ℕ) * 2 ^ (r + 1)) with hC
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr1
  have hC0 : 0 < C := by positivity
  set K₁ : ℝ → ℝ := fun t => (max t 0 / c₀) ^ (1/s) with hK₁
  set D : ℝ := (2 / c₀ * (C ^ q / q)) ^ (1/s) with hD
  have hD0 : 0 ≤ D := by positivity
  set K₂ : ℝ → ℝ := fun t => D * (max t 0) ^ (-(1/(2*p))) with hK₂
  have hK₁0 : ∀ t, 0 ≤ K₁ t := fun t => by positivity
  have hK₂0 : ∀ t, 0 ≤ K₂ t := fun t => by positivity
  refine ⟨fun t => 1 + K₁ t + K₂ t, by fun_prop, fun t => by linarith [hK₁0 t, hK₂0 t], ?_, ?_⟩
  · -- integrability
    have hb : ∀ t, (1 + K₁ t + K₂ t) ^ p ≤ 3 ^ p * (1 + K₁ t ^ p + K₂ t ^ p) := by
      intro t
      set M := max 1 (max (K₁ t) (K₂ t))
      have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
      have h1 : 1 + K₁ t + K₂ t ≤ 3 * M := by
        have a1 : 1 ≤ M := le_max_left _ _
        have a2 : K₁ t ≤ M := (le_max_left _ _).trans (le_max_right _ _)
        have a3 : K₂ t ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        linarith
      have h2 : M ^ p ≤ 1 + K₁ t ^ p + K₂ t ^ p := by
        have b1 : 0 ≤ K₁ t ^ p := Real.rpow_nonneg (hK₁0 t) _
        have b2 : 0 ≤ K₂ t ^ p := Real.rpow_nonneg (hK₂0 t) _
        rcases max_cases 1 (max (K₁ t) (K₂ t)) with ⟨h, _⟩ | ⟨h, _⟩
        · change (max 1 _) ^ p ≤ _
          rw [h, Real.one_rpow]; linarith
        · change (max 1 _) ^ p ≤ _
          rw [h]
          rcases max_cases (K₁ t) (K₂ t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
      calc _ ≤ (3 * M) ^ p := Real.rpow_le_rpow (by linarith [hK₁0 t, hK₂0 t]) h1 hp.le
        _ = 3 ^ p * M ^ p := Real.mul_rpow (by norm_num) hM
        _ ≤ _ := by gcongr
    have i1 : Integrable (fun t => K₁ t ^ p) (gam r) := by
      have h1 := (integrable_rpow_gam hr1 (r := r) (a := 1/s*p)
        (by have : 0 < 1/s*p := by positivity
            linarith)).const_mul ((1/c₀) ^ (1/s*p))
      refine h1.congr ?_
      filter_upwards [gam_ae_nonneg r] with t ht
      simp only [hK₁]
      rw [max_eq_left ht, ← Real.rpow_mul (by positivity), div_eq_mul_one_div t c₀,
        Real.mul_rpow ht (by positivity)]
      ring
    have i2 : Integrable (fun t => K₂ t ^ p) (gam r) := by
      have h1 := (integrable_rpow_gam hr1 (r := r) (a := -(1/2)) (by norm_num)).const_mul (D ^ p)
      refine h1.congr ?_
      filter_upwards [gam_ae_nonneg r] with t ht
      simp only [hK₂]
      rw [max_eq_left ht, Real.mul_rpow hD0 (by positivity), ← Real.rpow_mul ht]
      congr 2; field_simp
    refine Integrable.mono' ((((integrable_const 1).add i1).add i2).const_mul (3 ^ p))
      (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by have := hK₁0 t; have := hK₂0 t; positivity)]
    exact hb t
  · intro u hu
    have hc' := hc0 u hu
    have h0 : ∀ᵐ t ∂gam r, t ≠ 0 := by rw [ae_iff]; simpa using gam_singleton r 0
    filter_upwards [hu.upper hr1 hs hc hc', hu.eq, gam_ae_nonneg r, h0] with t h1 h2 ht ht0
    have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    by_cases hut : 0 ≤ u t
    · rw [abs_of_nonneg hut]
      have : u t ≤ K₁ t := by
        rw [ppow_of_nonneg hut] at h1
        simp only [hK₁]
        rw [max_eq_left ht]
        calc u t = ((u t) ^ s) ^ (1/s) := by
              rw [← Real.rpow_mul hut, mul_one_div_cancel hs.ne', Real.rpow_one]
          _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      linarith [hK₂0 t]
    · rw [not_le] at hut
      rw [abs_of_neg hut]
      set x := -u t with hx
      have hx0 : 0 < x := by linarith
      have h3 := h2 hut
      have h4 := hu.lower hr1 hs hc hc' hx0.le
      rw [show -x = u t by simp [hx], h3] at h4
      have h5 : t ≤ C * Real.exp (-(c₀ * x ^ s / 2)) := by
        refine h4.trans ?_
        rw [hC, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hr_le_exp (r+1) (by positivity)) (by positivity)
      have h6 : c₀ * x ^ s / 2 ≤ Real.log (C / t) := by
        rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ htp]
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at h5
        linarith
      have h7 : Real.log (C / t) ≤ (C/t) ^ q / q := Real.log_le_rpow_div (by positivity) hq0
      have h8 : x ^ s ≤ 2 / c₀ * (C ^ q / q) * t ^ (-q) := by
        have h9 := h6.trans h7
        rw [Real.div_rpow hC0.le ht] at h9
        rw [Real.rpow_neg ht]
        have : 0 < t ^ q := by positivity
        rw [div_le_iff₀ (by norm_num)] at h9
        calc x ^ s = c₀ * x ^ s / c₀ := by field_simp
          _ ≤ (C ^ q / t ^ q / q * 2) / c₀ := by gcongr
          _ = _ := by field_simp
      have : x ≤ K₂ t := by
        simp only [hK₂, hD]
        rw [max_eq_left ht]
        calc x = (x ^ s) ^ (1/s) := by
              rw [← Real.rpow_mul hx0.le, mul_one_div_cancel hs.ne', Real.rpow_one]
          _ ≤ (2 / c₀ * (C ^ q / q) * t ^ (-q)) ^ (1/s) :=
              Real.rpow_le_rpow (by positivity) h8 (by positivity)
          _ = _ := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht]
              congr 2; rw [hq]; field_simp
      linarith [hK₁0 t]

end Tours
