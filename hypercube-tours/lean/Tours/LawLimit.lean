module

public import Tours.TreeMsg
public import Tours.Quantile
public import Tours.Cutoff

/-!
# The law of the messages in regular trees of large degree

The message of depth `k` in the `n`-ary tree, with costs rescaled by `(n+1)^{1/s}`, is
represented as a function `u_n(Γ)` of a Gamma variable, and `u_n → ext r s L k b` almost
everywhere.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace Tours

variable {r : ℕ} {s L : ℝ}

/-! ## Quantile functions with respect to the Gamma law -/

/-- The nondecreasing function of `Γ` with law `μ`. -/
noncomputable def qf (r : ℕ) (L : ℝ) (μ : Measure ℝ) (t : ℝ) : ℝ :=
  sSup {x | x ∈ Set.Icc (-L) L ∧ hr r (max t 0) ≤ μ.real (Set.Ici x)}

lemma le_qf (hr1 : 1 ≤ r) (hL : 0 ≤ L) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-L) L)ᶜ = 0) {x : ℝ} (hx : x ∈ Set.Icc (-L) L) (t : ℝ) :
    x ≤ qf r L μ t ↔ hr r (max t 0) ≤ μ.real (Set.Ici x) := by
  set S := {x | x ∈ Set.Icc (-L) L ∧ hr r (max t 0) ≤ μ.real (Set.Ici x)} with hS
  have hbot : -L ∈ S := by
    refine ⟨⟨le_rfl, by linarith⟩, ?_⟩
    have : μ.real (Set.Ici (-L)) = 1 := by
      rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Ici).1, ENNReal.toReal_one]
      refine measure_mono_null (fun y hy => ?_) hμ
      exact fun h => hy h.1
    rw [this]; exact hr_le_one hr1 (le_max_right _ _)
  have hbd : BddAbove S := ⟨L, fun y hy => hy.1.2⟩
  constructor
  · intro h
    set z : ℕ → ℝ := fun n => x - 1 / ((n:ℝ) + 1) with hz
    have hzx : ∀ n, z n < x := fun n => by
      have : 0 < 1 / ((n:ℝ) + 1) := by positivity
      simp only [hz]; linarith
    refine ge_of_tendsto' (x := atTop) (f := fun n => μ.real (Set.Ici (z n))) ?_ fun n => ?_
    · have h2 : Set.Ici x = ⋂ n, Set.Ici (z n) := by
        ext y; simp only [Set.mem_Ici, Set.mem_iInter]
        refine ⟨fun h n => (hzx n).le.trans h, fun h => ?_⟩
        refine le_of_tendsto' (x := atTop) (f := z) ?_ h
        simpa [hz] using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h1 : Tendsto (fun n => μ (Set.Ici (z n))) atTop (𝓝 (μ (Set.Ici x))) := by
        rw [h2]
        refine tendsto_measure_iInter_atTop (fun n => measurableSet_Ici.nullMeasurableSet)
          (fun a b hab => Set.Ici_subset_Ici.2 ?_) ⟨0, measure_ne_top _ _⟩
        simp only [hz]
        have : (a:ℝ) ≤ b := by exact_mod_cast hab
        gcongr
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
    · obtain ⟨y, hy, hzy⟩ := exists_lt_of_lt_csSup ⟨_, hbot⟩ ((hzx n).trans_le h)
      exact hy.2.trans (measureReal_mono (Set.Ici_subset_Ici.2 hzy.le))
  · intro h; exact le_csSup hbd ⟨hx, h⟩

lemma qf_mem (hr1 : 1 ≤ r) (hL : 0 ≤ L) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-L) L)ᶜ = 0) (t : ℝ) : qf r L μ t ∈ Set.Icc (-L) L := by
  have hbot : -L ∈ {x | x ∈ Set.Icc (-L) L ∧ hr r (max t 0) ≤ μ.real (Set.Ici x)} := by
    refine ⟨⟨le_rfl, by linarith⟩, ?_⟩
    have : μ.real (Set.Ici (-L)) = 1 := by
      rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Ici).1, ENNReal.toReal_one]
      refine measure_mono_null (fun y hy => ?_) hμ
      exact fun h => hy h.1
    rw [this]; exact hr_le_one hr1 (le_max_right _ _)
  exact ⟨le_csSup ⟨L, fun y hy => hy.1.2⟩ hbot, csSup_le ⟨_, hbot⟩ fun y hy => hy.1.2⟩

lemma good_qf (hr1 : 1 ≤ r) (hL : 0 ≤ L) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-L) L)ᶜ = 0) : Good L (qf r L μ) := by
  refine ⟨Monotone.measurable fun a b hab => ?_, fun t => (qf_mem hr1 hL hμ t).1,
    fun t => (qf_mem hr1 hL hμ t).2⟩
  have h1 := qf_mem hr1 hL hμ a
  rw [le_qf hr1 hL hμ h1]
  exact (hr_anti hr1 (le_max_right _ _) (max_le_max_right _ hab)).trans
    ((le_qf hr1 hL hμ h1 a).1 le_rfl)

/-- `P(h_r(Γ) ≤ c) = c`. -/
lemma gam_hr_le (hr1 : 1 ≤ r) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (gam r).real {t | hr r (max t 0) ≤ c} = c := by
  have := isProb_gam hr1
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    have : {t : ℝ | hr r (max t 0) ≤ 0} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hr_pos hr1 (le_max_right _ _)
    rw [this]; simp
  · obtain ⟨b, hb, hb0⟩ := (((tendsto_hr_atTop r).eventually (gt_mem_nhds h)).and
      (eventually_ge_atTop 0)).exists
    obtain ⟨a, ha, hac⟩ := intermediate_value_Icc' hb0 (continuous_hr r).continuousOn
      (show c ∈ Set.Icc (hr r b) (hr r 0) by rw [hr_zero hr1]; exact ⟨hb.le, h1⟩)
    conv_rhs => rw [← hac, ← gam_Ici hr1 ha.1]
    refine measureReal_congr ?_
    filter_upwards [gam_ae_nonneg r] with t ht
    change hr r (max t 0) ≤ c ↔ a ≤ t
    rw [max_eq_left ht, ← hac]
    exact (strictAntiOn_hr hr1).le_iff_ge ht ha.1

lemma map_qf (hr1 : 1 ≤ r) (hL : 0 ≤ L) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-L) L)ᶜ = 0) : (gam r).map (qf r L μ) = μ := by
  have := isProb_gam hr1
  have hg := good_qf hr1 hL hμ
  have hp : IsProbabilityMeasure ((gam r).map (qf r L μ)) :=
    ⟨by rw [Measure.map_apply hg.meas MeasurableSet.univ]; simp⟩
  refine Measure.ext_of_Ici _ _ fun x => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change ((gam r).map (qf r L μ)).real _ = μ.real _
  rw [map_measureReal_apply hg.meas measurableSet_Ici]
  by_cases h1 : x ∈ Set.Icc (-L) L
  · rw [← gam_hr_le hr1 (measureReal_nonneg (μ := μ) (s := Set.Ici x)) measureReal_le_one]
    refine congrArg _ ?_
    ext t; exact le_qf hr1 hL hμ h1 t
  · by_cases h2 : x < -L
    · have e1 : qf r L μ ⁻¹' Set.Ici x = Set.univ := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
        linarith [hg.lo t]
      have e2 : μ.real (Set.Ici x) = 1 := by
        rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Ici).1, ENNReal.toReal_one]
        refine measure_mono_null (fun y hy => ?_) hμ
        exact fun h => hy (h2.le.trans h.1)
      rw [e1, e2]; simp
    · have h3 : L < x := by
        by_contra hc; exact h1 ⟨not_lt.1 h2, not_lt.1 hc⟩
      have e1 : qf r L μ ⁻¹' Set.Ici x = ∅ := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
        linarith [hg.hi t]
      have e2 : μ (Set.Ici x) = 0 :=
        measure_mono_null (t := (Set.Icc (-L) L)ᶜ)
          (fun y (hy : x ≤ y) h => absurd h.2 (by linarith)) hμ
      rw [e1, measureReal_def (μ := μ), e2]; simp

/-- Convergence of survival functions implies convergence of the quantile functions. -/
lemma tendsto_qf (hr1 : 1 ≤ r) (hs : 0 < s) (hL : 0 ≤ L) {u : ℝ → ℝ} (hu : Good L u)
    {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ n, μ n (Set.Icc (-L) L)ᶜ = 0)
    (hconv : ∀ x ∈ Set.Icc (-L) L,
      Tendsto (fun n => (μ n).real (Set.Ici x)) atTop (𝓝 (hr r (Au r s u x)))) :
    ∀ᵐ t ∂gam r, Tendsto (fun n => qf r L (μ n) t) atTop (𝓝 (RR r s L u t)) := by
  have := isProb_gam hr1
  have h0 : ∀ᵐ t ∂gam r, t ≠ 0 := by rw [ae_iff]; simpa using gam_singleton r 0
  filter_upwards [gam_ae_nonneg r, h0] with t ht ht0
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  obtain ⟨hy, -⟩ := RR_mem hr1 hs hL hu t
  set y := RR r s L u t with hyd
  rw [tendsto_order]
  constructor
  · intro a ha
    -- a point `x` strictly between
    set x := max (-L) ((a + y)/2) with hx
    by_cases haL : a < -L
    · exact Eventually.of_forall fun n => haL.trans_le (qf_mem hr1 hL (hμ n) t).1
    rw [not_lt] at haL
    have hxy : x < y := max_lt (haL.trans_lt ha) (by linarith)
    have hax : a < x := (by linarith : a < (a+y)/2).trans_le (le_max_right _ _)
    have hxm : x ∈ Set.Icc (-L) L := ⟨le_max_left _ _, hxy.le.trans hy.2⟩
    have hAx : Au r s u x < t := by
      have h1 := (le_RR hr1 hs hL hu hxm t).1 hxy.le
      rw [max_eq_left ht] at h1
      refine lt_of_le_of_ne h1 fun heq => ?_
      -- `A` is strictly increasing where it is positive
      have h2 := (le_RR hr1 hs hL hu hy t).1 le_rfl
      rw [max_eq_left ht, ← heq] at h2
      have h3 : ∫ t', (ppow s (y + u t') - ppow s (x + u t')) ∂gam r = 0 := by
        rw [integral_sub (hu.integrable hr1 hs y) (hu.integrable hr1 hs x)]
        refine le_antisymm (sub_nonpos.2 h2) (sub_nonneg.2 ?_)
        exact hu.Au_mono hr1 hs hu (fun _ => le_rfl) hxy.le
      rw [integral_eq_zero_iff_of_nonneg
        (fun t' => sub_nonneg.2 (ppow_mono hs (by linarith)))
        ((hu.integrable hr1 hs y).sub (hu.integrable hr1 hs x))] at h3
      have h4 : Au r s u x = 0 := by
        have : ∀ᵐ t' ∂gam r, ppow s (x + u t') = 0 := by
          filter_upwards [h3] with t' h5
          simp only [Pi.zero_apply] at h5
          by_contra hne
          have h6 : 0 < y + u t' := by
            by_contra hc
            exact hne (ppow_of_nonpos hs (by linarith))
          have := ppow_lt (s := s) hs (x := x + u t') (y := y + u t') h6 (by linarith)
          linarith
        unfold Au; rw [integral_congr_ae this]; simp
      linarith
    have h1 : hr r (max t 0) < hr r (Au r s u x) := by
      rw [max_eq_left ht]
      exact strictAntiOn_hr hr1 (Set.mem_Ici.2 (Au_nonneg _ _)) (Set.mem_Ici.2 ht) hAx
    filter_upwards [(hconv x hxm).eventually (lt_mem_nhds h1)] with n hn
    exact hax.trans_le ((le_qf hr1 hL (hμ n) hxm t).2 hn.le)
  · intro b hb
    set x := (y + b) / 2 with hx
    by_cases hbL : L < b
    · exact Eventually.of_forall fun n => (qf_mem hr1 hL (hμ n) t).2.trans_lt hbL
    rw [not_lt] at hbL
    have hyx : y < x := by rw [hx]; linarith
    have hxb : x < b := by rw [hx]; linarith
    have hxm : x ∈ Set.Icc (-L) L := ⟨hy.1.trans hyx.le, hxb.le.trans hbL⟩
    have hAx : t < Au r s u x := by
      have h1 := mt (le_RR hr1 hs hL hu hxm t).2 (not_le.2 hyx)
      rw [max_eq_left ht] at h1; exact not_le.1 h1
    have h1 : hr r (Au r s u x) < hr r (max t 0) := by
      rw [max_eq_left ht]
      exact strictAntiOn_hr hr1 (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (Au_nonneg _ _)) hAx
    filter_upwards [(hconv x hxm).eventually (gt_mem_nhds h1)] with n hn
    refine lt_of_lt_of_le (not_le.1 fun hc => ?_) hxb.le
    exact absurd ((le_qf hr1 hL (hμ n) hxm t).1 hc) (not_le.2 hn)

/-! ## The binomial law -/

lemma pi_count {β : Type*} [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ] {D : ℕ}
    {B : Set β} (hB : MeasurableSet B) [DecidablePred (· ∈ B)] (j : ℕ) :
    (Measure.pi fun _ : Fin D => μ).real {z | #{c | z c ∈ B} = j}
      = (D.choose j : ℝ) * μ.real B ^ j * (1 - μ.real B) ^ (D - j) := by
  classical
  have h1 : {z : Fin D → β | #{c | z c ∈ B} = j}
      = ⋃ T ∈ (univ : Finset (Fin D)).powersetCard j,
          Set.pi Set.univ fun c => if c ∈ T then B else Bᶜ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, mem_powersetCard, Set.mem_univ_pi]
    constructor
    · intro h
      refine ⟨_, ⟨subset_univ _, h⟩, fun c => ?_⟩
      by_cases hc : z c ∈ B
      · simp [hc]
      · simp [hc]
    · rintro ⟨T, ⟨-, hT⟩, h⟩
      rw [← hT]; congr 1; ext c
      simp only [mem_filter, mem_univ, true_and]
      have := h c
      by_cases hc : c ∈ T
      · simpa [hc] using this
      · simpa [hc] using this
  have hm : ∀ T : Finset (Fin D), MeasurableSet
      (Set.pi Set.univ fun c => if c ∈ T then B else Bᶜ) := fun T =>
    MeasurableSet.univ_pi fun c => by split_ifs; exacts [hB, hB.compl]
  rw [h1, measureReal_biUnion_finset _ fun T _ => hm T]
  · have h2 : ∀ T ∈ (univ : Finset (Fin D)).powersetCard j,
        (Measure.pi fun _ : Fin D => μ).real (Set.pi Set.univ fun c => if c ∈ T then B else Bᶜ)
          = μ.real B ^ j * (1 - μ.real B) ^ (D - j) := by
      intro T hT
      have hTc := (mem_powersetCard.1 hT).2
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      have h3 : ∀ c, (μ (if c ∈ T then B else Bᶜ)).toReal
          = if c ∈ T then μ.real B else 1 - μ.real B := by
        intro c; split_ifs
        · rfl
        · exact probReal_compl_eq_one_sub hB
      simp_rw [h3]
      rw [prod_ite, prod_const, prod_const]
      congr 2
      · rw [← hTc]; congr 1; ext c; simp
      · have : (univ.filter fun c => c ∉ T) = Tᶜ := by ext c; simp
        rw [this, card_compl, Fintype.card_fin, hTc]
    rw [sum_congr rfl h2, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]
  · intro T _ T' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz hz'
    refine hne (Finset.ext fun c => ?_)
    have h3 := hz c (Set.mem_univ _); have h4 := hz' c (Set.mem_univ _)
    by_cases a : c ∈ T <;> by_cases b : c ∈ T' <;> simp_all

lemma pi_count_lt {β : Type*} [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ]
    {D : ℕ} {B : Set β} (hB : MeasurableSet B) [DecidablePred (· ∈ B)] (r : ℕ) :
    (Measure.pi fun _ : Fin D => μ).real {z | #{c | z c ∈ B} < r}
      = ∑ j ∈ range r, (D.choose j : ℝ) * μ.real B ^ j * (1 - μ.real B) ^ (D - j) := by
  have hm : Measurable fun z : Fin D → β => #{c | z c ∈ B} := by
    simp_rw [card_filter]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (measurable_pi_apply i hB) measurable_const measurable_const
  have h1 : {z : Fin D → β | #{c | z c ∈ B} < r}
      = ⋃ j ∈ range r, {z : Fin D → β | #{c | z c ∈ B} = j} := by
    ext z; simp
  have hm' : ∀ j ∈ range r, MeasurableSet {z : Fin D → β | #{c | z c ∈ B} = j} := fun j _ =>
    hm (measurableSet_singleton j)
  rw [h1, measureReal_biUnion_finset _ hm']
  · exact sum_congr rfl fun j _ => pi_count μ hB j
  · intro j _ j' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz hz'
    exact hne (hz.symm.trans hz')

/-- The Poisson limit. -/
lemma tendsto_binom {p : ℕ → ℝ} {a : ℝ} (h : Tendsto (fun n : ℕ => (n:ℝ) * p n) atTop (𝓝 a))
    (r : ℕ) : Tendsto (fun n : ℕ => ∑ j ∈ range r, (n.choose j : ℝ) * p n ^ j
      * (1 - p n) ^ (n - j)) atTop (𝓝 (hr r a)) := by
  unfold hr
  rw [mul_sum]
  refine tendsto_finsetSum _ fun j _ => ?_
  have := tendsto_choose_mul_pow_of_tendsto_mul_atTop j h
  rwa [mul_div_assoc] at this

/-! ## One step of the recursion -/

lemma Phi_one (hs : 0 < s) (c : ℝ) : Phi s (fun _ => 1) c = ppow s c := by
  unfold Phi
  have h1 : ∀ v : ℝ, v ∈ Set.Ioi (0:ℝ) →
      (Set.Iio c).indicator (fun _ => (1:ℝ)) (v ^ (1/s))
        = (Set.Ioo 0 (ppow s c)).indicator (fun _ => (1:ℝ)) v := by
    intro v (hv : 0 < v)
    have key : v ^ (1/s) < c ↔ v < ppow s c := by
      by_cases hc : 0 < c
      · rw [ppow_of_nonneg hc.le]
        constructor
        · intro h
          have := Real.rpow_lt_rpow (by positivity) h hs
          rwa [← Real.rpow_mul hv.le, one_div_mul_cancel hs.ne', Real.rpow_one] at this
        · intro h
          have := Real.rpow_lt_rpow hv.le h (show 0 < 1/s by positivity)
          rwa [← Real.rpow_mul hc.le, mul_one_div_cancel hs.ne', Real.rpow_one] at this
      · rw [ppow_of_nonpos hs (not_lt.1 hc)]
        have : 0 < v ^ (1/s) := by positivity
        constructor <;> intro <;> linarith [not_lt.1 hc]
    by_cases h : v ^ (1/s) < c
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 h), Set.indicator_of_mem]
      exact ⟨hv, key.1 h⟩
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_notMem]
      exact fun h' => h (key.2 h'.2)
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Ioo]
  have : Set.Ioi 0 ∩ Set.Ioo 0 (ppow s c) = Set.Ioo 0 (ppow s c) :=
    Set.inter_eq_right.2 fun x hx => hx.1
  rw [this]
  simp [ppow_nonneg]

/-- `d P(W < c_d) → c_+^s`, for `d = n + 1`. -/
lemma tendsto_mass (hs : 0 < s) {ρ : Measure ℝ} (h : IsCostLaw s ρ) {K : ℝ}
    {S : ℕ → Set ℝ} {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) (hcK : ∀ n, c n ≤ K)
    (hS : ∀ n, S n = Set.Iio (c n) ∨ S n = Set.Iic (c n)) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ):ℝ) * (rsc s ρ (n+1)).real (S n)) atTop
      (𝓝 (ppow s c₀)) := by
  have hSm : ∀ n, MeasurableSet (S n) := fun n => by
    rcases hS n with h | h <;> rw [h]; exacts [measurableSet_Iio, measurableSet_Iic]
  have h1 := tendsto_edge hs h (φ := fun _ => 1) measurable_const continuousOn_const
    (K := K) (B := 1) (fun _ _ _ => by simp) (S := fun d => S (d - 1)) (c := fun d => c (d - 1))
    (hc.comp (tendsto_sub_atTop_nat 1)) (fun n => hcK _) (fun n => hS _)
  rw [Phi_one hs] at h1
  refine ((tendsto_add_atTop_iff_nat 1).2 h1).congr fun n => ?_
  simp only [Nat.add_sub_cancel]
  congr 1
  exact integral_indicator_one (hSm n)

lemma lawStep_support {ρ μ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    {D : ℕ} (hr1 : 1 ≤ r) (hL : 0 ≤ L) (hρ : ∀ᵐ w ∂ρ, 0 ≤ w) (hμ : μ (Set.Icc (-L) L)ᶜ = 0) :
    lawStep ρ D L r μ (Set.Icc (-L) L)ᶜ = 0 := by
  unfold lawStep
  rw [Measure.map_apply (measurable_step hr1) measurableSet_Icc.compl]
  have h1 : ∀ᵐ z ∂ρ.prod μ, 0 ≤ z.1 ∧ z.2 ≤ L := by
    have a1 := Measure.quasiMeasurePreserving_fst (μ := ρ) (ν := μ) |>.ae hρ
    have h2 : ∀ᵐ y ∂μ, y ≤ L := by
      rw [ae_iff]; exact measure_mono_null (t := (Set.Icc (-L) L)ᶜ) (fun y hy h => hy h.2) hμ
    have a2 := Measure.quasiMeasurePreserving_snd (μ := ρ) (ν := μ) |>.ae h2
    filter_upwards [a1, a2] with z h h' using ⟨h, h'⟩
  have h2 : ∀ᵐ z ∂Measure.pi fun _ : Fin D => ρ.prod μ, ∀ c, 0 ≤ (z c).1 ∧ (z c).2 ≤ L :=
    ae_all_iff.2 fun c =>
      (measurePreserving_eval (fun _ : Fin D => ρ.prod μ) c).quasiMeasurePreserving.ae h1
  refine measure_mono_null (t := {z | ¬ ∀ c, 0 ≤ (z c).1 ∧ (z c).2 ≤ L})
    (fun z hz hc => hz ?_) (ae_iff.1 h2)
  exact ⟨neg_le_capOrd hr1 hL fun c _ => by linarith [(hc c).1, (hc c).2], capOrd_le hr1⟩

lemma lawStep_survival {ρ μ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    {D : ℕ} (hr1 : 1 ≤ r) {x : ℝ} (hx : x ≤ L) :
    (lawStep ρ D L r μ).real (Set.Ici x) = ∑ j ∈ range r, (D.choose j : ℝ)
      * (∫ y, ρ.real (Set.Iio (x + y)) ∂μ) ^ j
      * (1 - ∫ y, ρ.real (Set.Iio (x + y)) ∂μ) ^ (D - j) := by
  classical
  unfold lawStep
  rw [map_measureReal_apply (measurable_step hr1) measurableSet_Ici]
  have hB : MeasurableSet {z : ℝ × ℝ | z.1 - z.2 < x} :=
    measurableSet_lt (measurable_fst.sub measurable_snd) measurable_const
  have h1 : (fun z : Fin D → ℝ × ℝ => capOrd L r univ fun c => (z c).1 - (z c).2) ⁻¹' Set.Ici x
      = {z | #{c | z c ∈ {z : ℝ × ℝ | z.1 - z.2 < x}} < r} := by
    ext z
    exact (le_capOrd hr1).trans (and_iff_right hx)
  have h2 : (ρ.prod μ).real {z : ℝ × ℝ | z.1 - z.2 < x} = ∫ y, ρ.real (Set.Iio (x + y)) ∂μ := by
    rw [measureReal_def, Measure.prod_apply_symm hB, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => measureReal_nonneg)]
    · congr 1
      refine lintegral_congr fun y => ?_
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      congr 1; ext w
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Iio]
      exact sub_lt_iff_lt_add
    · have : Monotone fun y => ρ.real (Set.Iio (x + y)) := fun a b hab =>
        measureReal_mono (Set.Iio_subset_Iio (by linarith))
      exact this.measurable.aestronglyMeasurable
  rw [h1, pi_count_lt _ hB, h2]

/-- The representation of the messages of depth `k`, and its limit. -/
theorem exists_quantile (hr1 : 1 ≤ r) (hs : 0 < s) (hL : 0 ≤ L) {ρ : Measure ℝ}
    (hρ : IsCostLaw s ρ) (k : ℕ) (b : Bool) : ∃ u : ℕ → ℝ → ℝ, (∀ n, Good L (u n)) ∧
      (∀ n, tl (rsc s ρ (n+1)) n L r k b = (gam r).map (u n)) ∧
      ∀ᵐ t ∂gam r, Tendsto (fun n => u n t) atTop (𝓝 (ext r s L k b t)) := by
  have := isProb_gam hr1
  have hpr := fun n => isProb_rsc hρ (n+1)
  induction k generalizing b with
  | zero =>
    refine ⟨fun _ _ => if b then L else -L, fun n => good_ext hr1 hs hL 0 b, fun n => ?_,
      ae_of_all _ fun t => tendsto_const_nhds⟩
    rw [Measure.map_const]; simp [tl]
  | succ k ih =>
    obtain ⟨u, hu, hlaw, hconv⟩ := ih (!b)
    have hpt := fun n => isProb_tl (ρ := rsc s ρ (n+1)) (D := n) (L := L) hr1 k (!b)
    have hps := fun n => isProb_tl (ρ := rsc s ρ (n+1)) (D := n) (L := L) hr1 (k+1) b
    have hsup : ∀ n, tl (rsc s ρ (n+1)) n L r k (!b) (Set.Icc (-L) L)ᶜ = 0 := by
      intro n
      rw [hlaw n, Measure.map_apply (hu n).meas measurableSet_Icc.compl]
      convert measure_empty (μ := gam r)
      ext t
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact ⟨(hu n).lo t, (hu n).hi t⟩
    have hsup' : ∀ n, tl (rsc s ρ (n+1)) n L r (k+1) b (Set.Icc (-L) L)ᶜ = 0 := fun n =>
      lawStep_support hr1 hL (rsc_ae_nonneg hρ _) (hsup n)
    refine ⟨fun n => qf r L (tl (rsc s ρ (n+1)) n L r (k+1) b),
      fun n => good_qf hr1 hL (hsup' n), fun n => (map_qf hr1 hL (hsup' n)).symm, ?_⟩
    refine tendsto_qf hr1 hs hL (good_ext hr1 hs hL k (!b)) hsup' fun x hx => ?_
    obtain ⟨C, hC, hmass⟩ := rsc_mass hs hρ
    -- the expected number of scores below `x`
    have hA : Tendsto (fun n : ℕ => (n:ℝ) * ∫ y, (rsc s ρ (n+1)).real (Set.Iio (x + y))
        ∂tl (rsc s ρ (n+1)) n L r k (!b)) atTop (𝓝 (Au r s (ext r s L k (!b)) x)) := by
      have h1 : ∀ n : ℕ, (n:ℝ) * ∫ y, (rsc s ρ (n+1)).real (Set.Iio (x + y))
          ∂tl (rsc s ρ (n+1)) n L r k (!b)
          = ∫ t, (n:ℝ) * (rsc s ρ (n+1)).real (Set.Iio (x + u n t)) ∂gam r := by
        intro n
        have : Monotone fun y => (rsc s ρ (n+1)).real (Set.Iio (x + y)) := fun a b hab =>
          measureReal_mono (Set.Iio_subset_Iio (by linarith))
        rw [hlaw n, integral_map (hu n).meas.aemeasurable this.measurable.aestronglyMeasurable,
          integral_const_mul]
      simp_rw [h1]
      refine tendsto_integral_of_dominated_convergence (fun _ => C * (L + L) ^ s) (fun n => ?_)
        (integrable_const _) (fun n => ae_of_all _ fun t => ?_) ?_
      · have : Monotone fun y => (rsc s ρ (n+1)).real (Set.Iio (x + y)) := fun a b hab =>
          measureReal_mono (Set.Iio_subset_Iio (by linarith))
        exact ((this.measurable.comp (hu n).meas).const_mul _).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have h2 : (rsc s ρ (n+1)).real (Set.Iio (x + u n t))
            ≤ (rsc s ρ (n+1)).real (Set.Iic (L + L)) :=
          measureReal_mono fun w (hw : w < x + u n t) => by
            have := (hu n).hi t; have := hx.2
            change w ≤ L + L; linarith
        have h3 := hmass (n+1) (L + L) (Nat.succ_pos n) (by linarith)
        have hn : (0:ℝ) < ((n+1 : ℕ):ℝ) := by positivity
        calc (n:ℝ) * _ ≤ ((n+1 : ℕ):ℝ) * (C * (L + L) ^ s / ((n+1 : ℕ):ℝ)) := by
              refine mul_le_mul (by push_cast; linarith) (h2.trans h3) measureReal_nonneg hn.le
          _ = _ := by field_simp
      · filter_upwards [hconv] with t ht
        have h2 := tendsto_mass hs hρ (K := L + L) (S := fun n => Set.Iio (x + u n t))
          (c := fun n => x + u n t) (ht.const_add x)
          (fun n => by linarith [(hu n).hi t, hx.2]) (fun n => Or.inl rfl)
        have h3 : Tendsto (fun n : ℕ => (n:ℝ) / ((n:ℝ) + 1)) atTop (𝓝 1) :=
          tendsto_natCast_div_add_atTop 1
        have h4 := h3.mul h2
        rw [one_mul] at h4
        refine h4.congr fun n => ?_
        push_cast
        have : (n:ℝ) + 1 ≠ 0 := by positivity
        field_simp
    refine (tendsto_binom hA r).congr fun n => ?_
    exact (lawStep_survival hr1 hx.2).symm

end Tours
