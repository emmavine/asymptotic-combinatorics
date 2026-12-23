module

public import Tours.Statement

/-! # Elementary facts on `h_r`, `(x)_+^s` and the Gamma law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace Tours

lemma hr_succ (r : ℕ) (a : ℝ) :
    hr (r + 1) a = hr r a + Real.exp (-a) * (a ^ r / (r.factorial : ℝ)) := by
  unfold hr; rw [sum_range_succ]; ring

/-- The Poisson weight `e^{-a} a^{r-1}/(r-1)!`. -/
noncomputable def pr (r : ℕ) (a : ℝ) : ℝ := Real.exp (-a) * (a ^ (r - 1) / ((r - 1).factorial : ℝ))

lemma hasDerivAt_hr {r : ℕ} (hr1 : 1 ≤ r) (a : ℝ) : HasDerivAt (hr r) (-pr r a) a := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  clear hr1
  have he : HasDerivAt (fun a : ℝ => Real.exp (-a)) (-Real.exp (-a)) a := by
    simpa using (hasDerivAt_neg a).exp
  induction k with
  | zero =>
    have : hr (0 + 1) = fun a : ℝ => Real.exp (-a) := by ext a; simp [hr]
    rw [this]; simpa [pr] using he
  | succ k ih =>
    have h1 : hr (k + 1 + 1) = fun a => hr (k+1) a
        + Real.exp (-a) * (a ^ (k+1) / ((k+1).factorial : ℝ)) := funext fun a => hr_succ _ a
    rw [h1]
    have h2 := ih.add (he.mul ((hasDerivAt_pow (k+1) a).div_const ((k+1).factorial : ℝ)))
    refine h2.congr_deriv ?_
    simp only [pr, Nat.add_sub_cancel]
    rw [Nat.factorial_succ]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma continuous_hr (r : ℕ) : Continuous (hr r) := by unfold hr; fun_prop

lemma pr_nonneg (r : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ pr r a := by unfold pr; positivity

lemma pr_pos (r : ℕ) {a : ℝ} (ha : 0 < a) : 0 < pr r a := by unfold pr; positivity

lemma continuous_pr (r : ℕ) : Continuous (pr r) := by unfold pr; fun_prop

lemma hr_zero {r : ℕ} (h : 1 ≤ r) : hr r 0 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  unfold hr; rw [sum_range_succ']; simp

lemma hr_pos {r : ℕ} (h : 1 ≤ r) {a : ℝ} (ha : 0 ≤ a) : 0 < hr r a := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  unfold hr
  refine mul_pos (Real.exp_pos _) ?_
  rw [sum_range_succ']
  have : 0 ≤ ∑ j ∈ range k, a ^ (j+1) / ((j+1).factorial : ℝ) := sum_nonneg fun _ _ => by positivity
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  linarith

lemma strictAntiOn_hr {r : ℕ} (h : 1 ≤ r) : StrictAntiOn (hr r) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuous_hr r).continuousOn fun a ha => ?_
  rw [interior_Ici] at ha
  rw [(hasDerivAt_hr h a).deriv]
  exact neg_lt_zero.2 (pr_pos r ha)

lemma hr_anti {r : ℕ} (h : 1 ≤ r) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : hr r b ≤ hr r a :=
  (strictAntiOn_hr h).antitoneOn ha (ha.trans hab) hab

lemma hr_le_one {r : ℕ} (h : 1 ≤ r) {a : ℝ} (ha : 0 ≤ a) : hr r a ≤ 1 :=
  hr_zero h ▸ hr_anti h le_rfl ha

lemma hr_mono_index {r r' : ℕ} (h : r ≤ r') {a : ℝ} (ha : 0 ≤ a) : hr r a ≤ hr r' a := by
  unfold hr
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono h)
    fun _ _ _ => by positivity) (Real.exp_pos _).le

lemma one_sub_hr_le {r : ℕ} (h : 1 ≤ r) {a : ℝ} (ha : 0 ≤ a) : 1 - hr r a ≤ a := by
  have h1 : hr 1 a ≤ hr r a := hr_mono_index h ha
  have h2 : hr 1 a = Real.exp (-a) := by simp [hr]
  have := Real.add_one_le_exp (-a)
  linarith

/-- `h_r(a) ≤ r 2^r e^{-a/2}`. -/
lemma hr_le_exp (r : ℕ) {a : ℝ} (ha : 0 ≤ a) : hr r a ≤ r * 2 ^ r * Real.exp (-(a/2)) := by
  unfold hr
  have h1 : ∀ j ∈ range r, a ^ j / (j.factorial : ℝ) ≤ 2 ^ r * Real.exp (a/2) := by
    intro j hj
    have h2 := Real.pow_div_factorial_le_exp (a/2) (by positivity) j
    have h3 : a ^ j / (j.factorial : ℝ) = 2 ^ j * ((a/2) ^ j / (j.factorial : ℝ)) := by
      rw [div_pow]; field_simp
    rw [h3]
    have h4 : (2:ℝ) ^ j ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) (mem_range.1 hj).le
    exact mul_le_mul h4 h2 (by positivity) (by positivity)
  calc _ ≤ Real.exp (-a) * ∑ _j ∈ range r, 2 ^ r * Real.exp (a/2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum h1) (Real.exp_pos _).le
    _ = r * 2 ^ r * (Real.exp (-a) * Real.exp (a/2)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma tendsto_hr_atTop (r : ℕ) : Tendsto (hr r) atTop (𝓝 0) := by
  have h : Tendsto (fun a : ℝ => r * 2 ^ r * Real.exp (-(a/2))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (zero_lt_two (α := ℝ)))).const_mul ((r:ℝ) * 2 ^ r)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with a ha
    unfold hr; positivity
  · filter_upwards [eventually_ge_atTop 0] with a ha using hr_le_exp r ha

/-! ## `(x)_+^s` -/

variable {s : ℝ}

lemma ppow_nonneg (s x : ℝ) : 0 ≤ ppow s x := Real.rpow_nonneg (le_max_right _ _) _

lemma ppow_of_nonpos (hs : 0 < s) {x : ℝ} (hx : x ≤ 0) : ppow s x = 0 := by
  unfold ppow; rw [max_eq_right hx, Real.zero_rpow hs.ne']

lemma ppow_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ppow s x = x ^ s := by
  unfold ppow; rw [max_eq_left hx]

lemma ppow_mono (hs : 0 < s) : Monotone (ppow s) := fun _ _ h =>
  Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right _ h) hs.le

lemma ppow_lt (hs : 0 < s) {x y : ℝ} (hy : 0 < y) (h : x < y) : ppow s x < ppow s y := by
  refine Real.rpow_lt_rpow (le_max_right _ _) ?_ hs
  rw [max_eq_left hy.le]; exact max_lt h hy

lemma ppow_pos {x : ℝ} (hx : 0 < x) : 0 < ppow s x := by
  rw [ppow_of_nonneg hx.le]; exact Real.rpow_pos_of_pos hx _

lemma continuous_ppow (hs : 0 < s) : Continuous (ppow s) := by
  unfold ppow
  exact (continuous_id.max continuous_const).rpow_const fun _ => Or.inr hs.le

/-! ## The Gamma law -/

/-- The law of the `r`-th point of a Poisson process of unit rate. -/
noncomputable def gam (r : ℕ) : Measure ℝ := gammaMeasure r 1

lemma isProb_gam {r : ℕ} (h : 1 ≤ r) : IsProbabilityMeasure (gam r) :=
  isProbabilityMeasure_gammaMeasure (by exact_mod_cast h) one_pos

lemma gam_neg (r : ℕ) : gam r (Set.Iio 0) = 0 := by
  unfold gam gammaMeasure
  rw [withDensity_apply _ measurableSet_Iio, lintegral_gammaPDF_of_nonpos le_rfl]

lemma gam_ae_nonneg (r : ℕ) : ∀ᵐ t ∂gam r, 0 ≤ t := by
  rw [ae_iff]; simpa [Set.Iio] using gam_neg r

lemma gam_singleton (r : ℕ) (x : ℝ) : gam r {x} = 0 := by
  unfold gam gammaMeasure
  exact withDensity_absolutelyContinuous _ _ (by simp)

lemma gammaPDFReal_eq {r : ℕ} (h : 1 ≤ r) {t : ℝ} (ht0 : 0 ≤ t) :
    gammaPDFReal r 1 t = pr r t := by
  unfold gammaPDFReal pr
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [if_pos ht0]
  have h1 : (((k+1 : ℕ) : ℝ) - 1) = k := by push_cast; ring
  rw [h1, Real.rpow_natCast, Real.rpow_natCast, one_pow]
  push_cast
  rw [Real.Gamma_nat_eq_factorial]
  simp only [Nat.add_sub_cancel, one_mul]
  ring

lemma gam_Ici {r : ℕ} (h : 1 ≤ r) {x : ℝ} (hx : 0 ≤ x) : (gam r).real (Set.Ici x) = hr r x := by
  have hpdf : ∀ t ∈ Set.Ioi x, gammaPDFReal r 1 t = pr r t := fun t ht =>
    gammaPDFReal_eq h (hx.trans (le_of_lt ht))
  have h0 : (gam r).real (Set.Ici x) = ∫ t in Set.Ioi x, pr r t := by
    have e1 : gam r (Set.Ici x) = gam r (Set.Ioi x) := by
      rw [← Set.Ioi_insert, Set.insert_eq]
      refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono Set.subset_union_right)
      rw [gam_singleton, zero_add]
    rw [measureReal_def, e1]
    unfold gam gammaMeasure
    rw [withDensity_apply _ measurableSet_Ioi]
    rw [← setIntegral_congr_fun measurableSet_Ioi hpdf]
    rw [integral_eq_lintegral_of_nonneg_ae]
    · rfl
    · exact (ae_of_all _ fun t => gammaPDFReal_nonneg (by exact_mod_cast h) one_pos t)
    · exact (measurable_gammaPDFReal _ _).aestronglyMeasurable
  rw [h0]
  have h2 := integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun a => - hr r a) (g' := pr r) (a := x)
    (l := 0) (fun a _ => (hasDerivAt_hr h a).neg.congr_deriv (neg_neg _))
    (fun a ha => pr_nonneg r (hx.trans (le_of_lt ha)))
    (by simpa using (tendsto_hr_atTop r).neg)
  rw [h2]; simp

lemma lintegral_gam {r : ℕ} (h : 1 ≤ r) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ t, f t ∂gam r = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (pr r t) * f t := by
  have hm : Measurable (gammaPDF r 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  unfold gam gammaMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hf, ← lintegral_add_compl (gammaPDF r 1 * f) (measurableSet_Ioi (a := (0:ℝ)))]
  have h1 : ∫⁻ t in (Set.Ioi (0:ℝ))ᶜ, (gammaPDF r 1 * f) t = 0 := by
    rw [Set.compl_Ioi, setLIntegral_congr Iio_ae_eq_Iic.symm]
    refine setLIntegral_eq_zero measurableSet_Iio fun t ht => ?_
    simp [gammaPDF_of_neg ht]
  rw [h1, add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [Pi.mul_apply]
  congr 1
  unfold gammaPDF
  rw [gammaPDFReal_eq h (le_of_lt ht)]

/-- `E Γ_r = r`, in the size-biased form `t γ_r(dt) = r γ_{r+1}(dt)`. -/
lemma lintegral_mul_gam {r : ℕ} (h : 1 ≤ r) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ t, ENNReal.ofReal t * f t ∂gam r = r * ∫⁻ t, f t ∂gam (r + 1) := by
  rw [lintegral_gam h _ (by fun_prop), lintegral_gam (by omega) f hf,
    ← lintegral_const_mul _ (by have := continuous_pr (r+1); fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (pr_nonneg r ht.le),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  unfold pr
  simp only [Nat.add_sub_cancel]
  rw [Nat.factorial_succ]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma integrable_id_gam {r : ℕ} (h : 1 ≤ r) : Integrable (fun t : ℝ => t) (gam r) := by
  haveI := isProb_gam (r := r + 1) (by omega)
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (gam_ae_nonneg r)]
  have := lintegral_mul_gam h (fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at this
  rw [this]; exact ENNReal.natCast_lt_top r

lemma integral_id_gam {r : ℕ} (h : 1 ≤ r) : ∫ t, t ∂gam r = r := by
  haveI := isProb_gam (r := r + 1) (by omega)
  rw [integral_eq_lintegral_of_nonneg_ae (gam_ae_nonneg r) measurable_id.aestronglyMeasurable]
  have := lintegral_mul_gam h (fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at this
  rw [this]; simp

/-- `E (Γ_r - a)_+ ≤ r h_{r+1}(a)`. -/
lemma integral_excess_gam {r : ℕ} (h : 1 ≤ r) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t, max (t - a) 0 ∂gam r ≤ r * hr (r + 1) a := by
  haveI := isProb_gam (r := r + 1) (by omega)
  haveI := isProb_gam h
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun t => max (t - a) 0)
    (ae_of_all _ fun t => le_max_right _ _) (by fun_prop)]
  have h1 : ∫⁻ t, ENNReal.ofReal (max (t - a) 0) ∂gam r
      ≤ ∫⁻ t, ENNReal.ofReal t * (Set.Ici a).indicator 1 t ∂gam r := by
    refine lintegral_mono_ae ?_
    filter_upwards [gam_ae_nonneg r] with t ht
    by_cases hta : a ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 hta)]
      simp only [Pi.one_apply, mul_one]
      exact ENNReal.ofReal_le_ofReal (max_le (by linarith) ht)
    · rw [max_eq_right (by linarith)]; simp
  rw [lintegral_mul_gam h _ (measurable_one.indicator measurableSet_Ici),
    lintegral_indicator_one measurableSet_Ici] at h1
  refine (ENNReal.toReal_mono ?_ h1).trans_eq ?_
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top r) (measure_ne_top _ _)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← gam_Ici (by omega) ha]; rfl

end Tours
