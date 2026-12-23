module

public import Tours.Equation

/-!
# Existence, uniqueness, and the limit of the cutoff solutions (Section 3)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace Tours

variable {r : ℕ} {s : ℝ}

/-! ## The expansion of `A` at infinity -/

lemma exists_lip (hs : 0 < s) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ : ℝ, -1 ≤ ρ ∨ ρ ≤ -1 →
    |ppow s (1 + ρ) - 1| ≤ M * |ρ| * (1 + |ρ|) ^ s := by
  have hc : ContDiffOn ℝ 1 (fun x : ℝ => x ^ s) (Set.Icc (1/2) (3/2)) := by
    intro x hx
    exact (Real.contDiffAt_rpow_const_of_ne (by linarith [hx.1])).contDiffWithinAt
  obtain ⟨C, hC⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨max C 4, le_trans (by norm_num) (le_max_right _ _), fun ρ _ => ?_⟩
  have h1 : 1 ≤ (1 + |ρ|) ^ s := Real.one_le_rpow (by linarith [abs_nonneg ρ]) hs.le
  by_cases h : |ρ| ≤ 1/2
  · have h2 := abs_le.1 h
    have h3 := hC.dist_le_mul (1 + ρ) ⟨by linarith, by linarith⟩ 1 ⟨by norm_num, by norm_num⟩
    simp only [Real.one_rpow, Real.dist_eq, add_sub_cancel_left] at h3
    rw [ppow_of_nonneg (by linarith)]
    calc _ ≤ (C:ℝ) * |ρ| := h3
      _ ≤ max (C:ℝ) 4 * |ρ| * 1 := by rw [mul_one]; gcongr; exact le_max_left _ _
      _ ≤ _ := by gcongr
  · rw [not_le] at h
    have h2 : ppow s (1 + ρ) ≤ (1 + |ρ|) ^ s := by
      rw [← ppow_of_nonneg (by positivity)]
      exact ppow_mono hs (by linarith [le_abs_self ρ])
    have h3 : |ppow s (1 + ρ) - 1| ≤ 2 * (1 + |ρ|) ^ s := by
      rw [abs_le]; constructor <;> linarith [ppow_nonneg s (1 + ρ)]
    refine h3.trans ?_
    have : 2 ≤ max (C:ℝ) 4 * |ρ| := by
      have := le_max_right (C:ℝ) 4
      nlinarith
    gcongr

lemma expansion (hr1 : 1 ≤ r) (hs : 0 < s) {u : ℝ → ℝ} (hu : Full r s u) {K : ℝ → ℝ}
    (hK1 : ∀ t, 1 ≤ K t) (hKi : Integrable (fun t => K t ^ (s + 1)) (gam r))
    (huK : ∀ᵐ t ∂gam r, |u t| ≤ K t) (b : ℝ) :
    Integrable u (gam r) ∧
    Tendsto (fun x => x ^ (1 - s) * (Au r s u (x + b) - x ^ s)) atTop
      (𝓝 (s * (b + ∫ t, u t ∂gam r))) := by
  have := isProb_gam hr1
  have hK1' : ∀ t, K t ≤ K t ^ (s + 1) := fun t => by
    calc K t = K t ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (hK1 t) (by linarith)
  have hui : Integrable u (gam r) := hKi.mono' hu.meas.aestronglyMeasurable
    (huK.mono fun t ht => by rw [Real.norm_eq_abs]; exact ht.trans (hK1' t))
  refine ⟨hui, ?_⟩
  obtain ⟨M, hM0, hM⟩ := exists_lip hs
  have hlim : s * (b + ∫ t, u t ∂gam r) = ∫ t, s * (b + u t) ∂gam r := by
    rw [integral_const_mul, integral_add (integrable_const _) hui]; simp
  rw [hlim]
  have hfun : (fun x => x ^ (1 - s) * (Au r s u (x + b) - x ^ s)) =ᶠ[atTop]
      fun x => ∫ t, x * (ppow s (1 + (b + u t) / x) - 1) ∂gam r := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h1 : ∀ t, x * (ppow s (1 + (b + u t) / x) - 1)
        = x ^ (1 - s) * (ppow s (x + b + u t) - x ^ s) := by
      intro t
      have h2 : ppow s (x + b + u t) = x ^ s * ppow s (1 + (b + u t) / x) := by
        unfold ppow
        rw [← Real.mul_rpow hx.le (le_max_right _ _), mul_max_of_nonneg _ _ hx.le, mul_zero]
        congr 2; field_simp; ring
      have h3 : x ^ (1 - s) * x ^ s = x := by rw [← Real.rpow_add hx]; simp
      rw [h2]
      calc _ = (x ^ (1-s) * x ^ s) * (ppow s (1 + (b + u t) / x) - 1) := by rw [h3]
        _ = _ := by ring
    simp_rw [h1]
    rw [integral_const_mul, integral_sub (hu.int _) (integrable_const _)]
    simp [Au]
  refine Tendsto.congr' hfun.symm ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => M * ((|b| + 2) ^ (s+1) * K t ^ (s+1))) ?_ ?_ ((hKi.const_mul _).const_mul _) ?_
  · refine Eventually.of_forall fun x => ?_
    have := (continuous_ppow hs).measurable
    have := hu.meas
    exact (((‹Measurable (ppow s)›.comp (by fun_prop :
      Measurable fun t => 1 + (b + u t) / x)).sub_const 1).const_mul x).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with x hx
    filter_upwards [huK] with t ht
    have hx0 : 0 < x := by linarith
    set c := b + u t with hc
    have hcK : 1 + |c| ≤ (|b| + 2) * K t := by
      have h1 := abs_add_le b (u t)
      have h2 := hK1 t
      have h3 := abs_nonneg b
      nlinarith
    have hcx : |c / x| ≤ |c| := by
      rw [abs_div, abs_of_pos hx0]; exact div_le_self (abs_nonneg _) hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx0]
    calc x * |ppow s (1 + c / x) - 1| ≤ x * (M * |c / x| * (1 + |c / x|) ^ s) := by
          gcongr; exact hM _ (le_total _ _)
      _ = M * |c| * (1 + |c / x|) ^ s := by
          rw [abs_div, abs_of_pos hx0]; field_simp
      _ ≤ M * (1 + |c|) * (1 + |c|) ^ s := by gcongr; linarith
      _ = M * (1 + |c|) ^ (s + 1) := by
          rw [Real.rpow_add_one (by positivity)]; ring
      _ ≤ M * ((|b| + 2) * K t) ^ (s + 1) := by gcongr
      _ = _ := by rw [Real.mul_rpow (by positivity) (by linarith [hK1 t])]
  · refine ae_of_all _ fun t => ?_
    set c := b + u t with hc
    have hd : HasDerivAt (fun h : ℝ => (1 + h) ^ s) s 0 := by
      have h1 := (hasDerivAt_id (0:ℝ)).const_add 1
      have h2 := h1.rpow_const (p := s) (Or.inl (by simp))
      simpa using h2
    have hd2 : HasDerivAt (fun y : ℝ => (1 + c * y) ^ s) (s * c) 0 := by
      have h1 : HasDerivAt (fun y : ℝ => c * y) c 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).const_mul c
      exact HasDerivAt.comp (h₂ := fun h : ℝ => (1 + h) ^ s) (0:ℝ) (by simpa using hd) h1
    have h3 := (hasDerivAt_iff_tendsto_slope_zero.1 hd2).comp
      (tendsto_inv_atTop_nhdsGT_zero.mono_right
        (nhdsWithin_mono (0:ℝ) fun x (hx : 0 < x) => hx.ne'))
    refine h3.congr' ?_
    have h4 : ∀ᶠ x : ℝ in atTop, 0 < 1 + c / x := by
      have : Tendsto (fun x : ℝ => 1 + c / x) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      exact this.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [h4, eventually_gt_atTop 0] with x hx hx0
    simp only [Function.comp_apply, zero_add, mul_zero, add_zero, Real.one_rpow, inv_inv,
      smul_eq_mul]
    rw [ppow_of_nonneg hx.le, div_eq_mul_inv]

/-- Solutions with their representation, dominated by a common function. -/
structure Rep (r : ℕ) (s : ℝ) (u : ℝ → ℝ) : Prop where
  full : Full r s u
  cont : ContinuousOn u (Set.Ioi 0)
  eq : ∀ t, 0 < t → Au r s u (u t) = t
  surj : ∀ x, ∃ t, 0 < t ∧ u t = x

lemma Rep.strictMono {u : ℝ → ℝ} (hs : 0 < s) (hu : Rep r s u) : StrictMono (Au r s u) := by
  refine (hu.full.Au_mono hs).strictMono_of_injective fun x y hxy => ?_
  obtain ⟨t, ht, rfl⟩ := hu.surj x
  obtain ⟨t', ht', rfl⟩ := hu.surj y
  rw [hu.eq t ht, hu.eq t' ht'] at hxy
  rw [hxy]

lemma Rep.large (hr1 : 1 ≤ r) (hs : 0 < s) {u v : ℝ → ℝ} (hu : Rep r s u) (hv : Rep r s v)
    {b : ℝ} (hb : ∫ t, v t ∂gam r - ∫ t, u t ∂gam r < b) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t → u t ≤ v t + b := by
  have := isProb_gam hr1
  obtain ⟨K, hKm, hK1, hKi, hKd⟩ := exists_dom hr1 hs (p := s + 1) (by linarith)
  obtain ⟨-, e1⟩ := expansion hr1 hs hu.full hK1 hKi (hKd u hu.full.sub) b
  obtain ⟨-, e2⟩ := expansion hr1 hs hv.full hK1 hKi (hKd v hv.full.sub) 0
  have hlt : s * (0 + ∫ t, v t ∂gam r) < s * (b + ∫ t, u t ∂gam r) := by
    apply mul_lt_mul_of_pos_left _ hs; linarith
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((e2.eventually_lt e1 hlt).and (eventually_gt_atTop 0))
  have hA : ∀ x, X ≤ x → Au r s v x < Au r s u (x + b) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hX x hx
    rw [add_zero] at h1
    have := lt_of_mul_lt_mul_left h1 (Real.rpow_nonneg h2.le _)
    linarith
  obtain ⟨T, hT, hTX⟩ := hv.surj X
  refine ⟨T, hT, fun t ht => ?_⟩
  have ht0 := hT.trans_le ht
  by_contra hc
  have h1 := hA (v t) (hTX ▸ hv.full.mono hT ht0 ht)
  have h2 := hu.full.Au_mono hs (not_le.1 hc).le
  rw [hv.eq t ht0] at h1
  rw [hu.eq t ht0] at h2
  linarith

lemma Rep.small (hs : 0 < s) {u v : ℝ → ℝ} (hu : Rep r s u) (hv : Rep r s v)
    {b T : ℝ} (hT : 0 < T) (h : ∀ t, T ≤ t → v t ≤ u t + b) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t, 0 < t → t ≤ T₀ → u t ≤ v t + b := by
  obtain ⟨T₀, hT₀, hv0⟩ := hv.surj (-v T)
  refine ⟨T₀, hT₀, fun t ht htT => ?_⟩
  have h1 : v t ≤ -v T := hv0 ▸ hv.full.mono ht hT₀ htT
  have h2 : Au r s v (v t) ≤ Au r s u (v t + b) := by
    refine integral_mono_ae (hv.full.int _) (hu.full.int _) ?_
    have h0 : ∀ᵐ t ∂gam r, t ≠ 0 := by rw [ae_iff]; simpa using gam_singleton r 0
    filter_upwards [gam_ae_nonneg r, h0] with t' ht' h0
    have ht'0 : 0 < t' := lt_of_le_of_ne ht' (Ne.symm h0)
    by_cases hc : 0 < v t + v t'
    · refine ppow_mono hs ?_
      have : T ≤ t' := by
        by_contra hlt
        have := hv.full.mono ht'0 hT (not_le.1 hlt).le
        linarith
      linarith [h t' this]
    · rw [ppow_of_nonpos hs (not_lt.1 hc)]; exact ppow_nonneg _ _
  rw [hv.eq t ht] at h2
  exact (hu.strictMono hs).le_iff_le.1 ((hu.eq t ht).le.trans h2)

/-- If `u ≤ v + b` everywhere, with equality at one point, there is equality far out. -/
lemma Rep.contact (hr1 : 1 ≤ r) (hs : 0 < s) {u v : ℝ → ℝ} (hu : Rep r s u) (hv : Rep r s v)
    {b : ℝ} (h : ∀ t, 0 < t → v t ≤ u t + b) {t₀ : ℝ} (ht₀ : 0 < t₀) (h0 : u t₀ = v t₀ + b)
    (T : ℝ) : ∃ t, T ≤ t ∧ 0 < t ∧ v t = u t + b := by
  have := isProb_gam hr1
  have hgpos : ∀ᵐ t ∂gam r, 0 < t := by
    have h0 : ∀ᵐ t ∂gam r, t ≠ 0 := by rw [ae_iff]; simpa using gam_singleton r 0
    filter_upwards [gam_ae_nonneg r, h0] with t h1 h2 using lt_of_le_of_ne h1 (Ne.symm h2)
  have hz : ∫ t, (ppow s (u t₀ + u t) - ppow s (v t₀ + v t)) ∂gam r = 0 := by
    rw [integral_sub (hu.full.int _) (hv.full.int _)]
    change Au r s u (u t₀) - Au r s v (v t₀) = 0
    rw [hu.eq t₀ ht₀, hv.eq t₀ ht₀, sub_self]
  have hle : 0 ≤ᵐ[gam r] fun t => ppow s (u t₀ + u t) - ppow s (v t₀ + v t) := by
    filter_upwards [hgpos] with t ht
    exact sub_nonneg.2 (ppow_mono hs (by linarith [h t ht]))
  rw [integral_eq_zero_iff_of_nonneg_ae hle ((hu.full.int _).sub (hv.full.int _))] at hz
  obtain ⟨T', hT', hvT⟩ := hv.surj (-v t₀ + 1)
  set M := max 0 (max T T')
  have hM : (gam r) (Set.Ici M) ≠ 0 := by
    intro h1
    have h2 := gam_Ici hr1 (le_max_left 0 (max T T'))
    rw [measureReal_def, h1] at h2
    exact (hr_pos hr1 (le_max_left _ _)).ne h2
  obtain ⟨t, htM, ht1, ht2⟩ : ∃ t ∈ Set.Ici M, 0 < t ∧
      ppow s (u t₀ + u t) - ppow s (v t₀ + v t) = 0 := by
    by_contra hcon
    push Not at hcon
    refine hM (measure_mono_null (fun t ht => ?_) (ae_iff.1 (hgpos.and hz)))
    exact fun h' => hcon t ht h'.1 h'.2
  have h3 : T ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans htM
  have h4 : T' ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans htM
  refine ⟨t, h3, ht1, le_antisymm (h t ht1) (not_lt.1 fun hlt => ?_)⟩
  have h5 : v T' ≤ v t := hv.full.mono hT' ht1 h4
  have := ppow_lt (s := s) hs (x := v t₀ + v t) (y := u t₀ + u t) (by linarith) (by linarith)
  linarith

/-- **Lemma 3.2**, for the representations. -/
theorem Rep.unique (hr1 : 1 ≤ r) (hs : 0 < s) {u v : ℝ → ℝ} (hu : Rep r s u) (hv : Rep r s v) :
    ∀ t, 0 < t → u t = v t := by
  have := isProb_gam hr1
  obtain ⟨K, hKm, hK1, hKi, hKd⟩ := exists_dom hr1 hs (p := s + 1) (by linarith)
  have hui := (expansion hr1 hs hu.full hK1 hKi (hKd u hu.full.sub) 0).1
  have hvi := (expansion hr1 hs hv.full hK1 hKi (hKd v hv.full.sub) 0).1
  set δ := |∫ t, v t ∂gam r - ∫ t, u t ∂gam r| with hδ
  have hgpos : ∀ᵐ t ∂gam r, 0 < t := by
    have h0 : ∀ᵐ t ∂gam r, t ≠ 0 := by rw [ae_iff]; simpa using gam_singleton r 0
    filter_upwards [gam_ae_nonneg r, h0] with t h1 h2 using lt_of_le_of_ne h1 (Ne.symm h2)
  have tails : ∀ b, δ < b → ∃ T₀ T₁ : ℝ, 0 < T₀ ∧ T₀ ≤ T₁ ∧
      ∀ t, 0 < t → t ∉ Set.Icc T₀ T₁ → |u t - v t| ≤ b := by
    intro b hb
    have h1 := abs_lt.1 hb
    obtain ⟨T1, hT1, l1⟩ := hu.large hr1 hs hv (b := b) h1.2
    obtain ⟨T2, hT2, l2⟩ := hv.large hr1 hs hu (b := b) (by linarith [h1.1])
    obtain ⟨S1, hS1, m1⟩ := hu.small hs hv hT2 l2
    obtain ⟨S2, hS2, m2⟩ := hv.small hs hu hT1 l1
    refine ⟨min (min S1 S2) (max T1 T2), max T1 T2, by positivity, min_le_right _ _,
      fun t ht hn => ?_⟩
    rw [abs_le]
    by_cases h : t < min (min S1 S2) (max T1 T2)
    · have a1 := m1 t ht (h.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
      have a2 := m2 t ht (h.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
      constructor <;> linarith
    · have : max T1 T2 < t := by
        by_contra hc; exact hn ⟨not_lt.1 h, not_lt.1 hc⟩
      have a1 := l1 t ((le_max_left _ _).trans this.le)
      have a2 := l2 t ((le_max_right _ _).trans this.le)
      constructor <;> linarith
  -- the difference is at most `δ`
  have hmain : ∀ t, 0 < t → |u t - v t| ≤ δ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t₂, ht₂, hlt⟩ := hcon
    obtain ⟨T₀, T₁, hT₀, hT, hout⟩ := tails ((δ + |u t₂ - v t₂|)/2) (by linarith)
    have hin : t₂ ∈ Set.Icc T₀ T₁ := by
      by_contra h; have := hout t₂ ht₂ h; linarith
    have hsub : Set.Icc T₀ T₁ ⊆ Set.Ioi 0 := fun t ht => hT₀.trans_le ht.1
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₂, hin⟩
      (((hu.cont.mono hsub).sub (hv.cont.mono hsub)).abs)
    have ht00 : 0 < t₀ := hsub ht₀
    set b := |u t₀ - v t₀| with hb
    have hb2 : |u t₂ - v t₂| ≤ b := hmax hin
    have hall : ∀ t, 0 < t → |u t - v t| ≤ b := by
      intro t ht
      by_cases h : t ∈ Set.Icc T₀ T₁
      · exact hmax h
      · have := hout t ht h; linarith
    obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t, T₁ + 1 ≤ t ∧ 0 < t ∧ |u t - v t| = b := by
      rcases abs_cases (u t₀ - v t₀) with ⟨h, h'⟩ | ⟨h, h'⟩
      · obtain ⟨t, a1, a2, a3⟩ := hu.contact hr1 hs hv (b := b)
          (fun t ht => by linarith [(abs_le.1 (hall t ht)).1]) ht00 (by linarith) (T₁ + 1)
        refine ⟨t, a1, a2, ?_⟩
        rw [show u t - v t = -b by linarith, abs_neg, abs_abs]
      · obtain ⟨t, a1, a2, a3⟩ := hv.contact hr1 hs hu (b := b)
          (fun t ht => by linarith [(abs_le.1 (hall t ht)).2]) ht00 (by linarith) (T₁ + 1)
        refine ⟨t, a1, a2, ?_⟩
        rw [show u t - v t = b by linarith, abs_abs]
    have := hout t ht2 (fun h => by linarith [h.2])
    linarith
  -- so the two solutions differ by a constant
  have key : ∀ u v : ℝ → ℝ, Rep r s u → Rep r s v → Integrable u (gam r) → Integrable v (gam r) →
      (∀ t, 0 < t → v t ≤ u t + (∫ t, v t ∂gam r - ∫ t, u t ∂gam r)) →
      ∫ t, v t ∂gam r - ∫ t, u t ∂gam r ≤ 0 := by
    intro u v hu hv hui hvi h
    set δ := ∫ t, v t ∂gam r - ∫ t, u t ∂gam r with hδ
    have hi : Integrable (fun t => u t + δ) (gam r) := hui.add (integrable_const δ)
    have hi2 : Integrable (fun t => u t + δ - v t) (gam r) := hi.sub hvi
    have hz : ∫ t, (u t + δ - v t) ∂gam r = 0 := by
      rw [integral_sub hi hvi, integral_add hui (integrable_const _)]
      simp [hδ]
    have hnn : 0 ≤ᵐ[gam r] fun t => u t + δ - v t := hgpos.mono fun t ht => by
      simp only [Pi.zero_apply]; linarith [h t ht]
    rw [integral_eq_zero_iff_of_nonneg_ae hnn hi2] at hz
    by_contra hpos
    rw [not_le] at hpos
    -- `v = u + δ` almost everywhere
    obtain ⟨T, hT, hT'⟩ := hv.surj 1
    have hex : ∃ t, 0 < t ∧ v t = u t + δ := by
      by_contra hcon
      push Not at hcon
      have hf : ∀ᵐ t ∂gam r, False := by
        filter_upwards [hgpos, hz] with t h1 h2
        exact hcon t h1 (by simp only [Pi.zero_apply] at h2; linarith)
      exact hf.exists.elim fun _ h => h
    obtain ⟨t, ht, htv⟩ := hex
    have h1 : Au r s v (v t) = Au r s u (u t + 2 * δ) := by
      refine integral_congr_ae ?_
      filter_upwards [hz] with t' h2
      simp only [Pi.zero_apply] at h2
      change ppow s _ = ppow s _
      congr 1; linarith
    have h2 := (hu.strictMono hs) (show u t < u t + 2 * δ by linarith)
    rw [← h1, hv.eq t ht, hu.eq t ht] at h2
    exact lt_irrefl _ h2
  have hzero : δ = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    rcases abs_cases (∫ t, v t ∂gam r - ∫ t, u t ∂gam r) with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [hδ, h]
      exact key u v hu hv hui hvi fun t ht => by linarith [(abs_le.1 (hmain t ht)).1]
    · rw [hδ, h, neg_sub]
      exact key v u hv hu hvi hui fun t ht => by linarith [(abs_le.1 (hmain t ht)).2]
  intro t ht
  have := hmain t ht
  rw [hzero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

theorem solution_unique (hr1 : 1 ≤ r) (hs : 0 < s) {μ ν : Measure ℝ} (hμ : IsSolution r s μ)
    (hν : IsSolution r s ν) : μ = ν := by
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := hμ.exists_rep hr1 hs
  obtain ⟨v, k1, k2, k3, k4, k5⟩ := hν.exists_rep hr1 hs
  rw [h2, k2]
  refine Measure.map_congr ?_
  have h0 : ∀ᵐ t ∂gam r, t ≠ 0 := by rw [ae_iff]; simpa using gam_singleton r 0
  filter_upwards [gam_ae_nonneg r, h0] with t a1 a2
  exact Rep.unique hr1 hs ⟨h1, h3, h4, h5⟩ ⟨k1, k3, k4, k5⟩ t (lt_of_le_of_ne a1 (Ne.symm a2))

/-! ## The cutoff solutions converge -/

lemma ext_mono (hr1 : 1 ≤ r) (hs : 0 < s) {L : ℝ} (hL : 0 ≤ L) (k : ℕ) (b : Bool) :
    Monotone (ext r s L k b) := by
  cases k with
  | zero => exact monotone_const
  | succ k =>
    intro a c hac
    have hg := good_ext hr1 hs hL k (!b)
    obtain ⟨h1, h2⟩ := RR_mem hr1 hs hL hg a
    exact (le_RR hr1 hs hL hg h1 c).2 (h2.trans (max_le_max_right _ hac))

lemma U_eq (hr1 : 1 ≤ r) (hs : 0 < s) {L : ℝ} (hL : 0 ≤ L) : ∀ᵐ t ∂gam r,
    Au r s (Ulim r s L) (Ulim r s L t) = min t (Au r s (Ulim r s L) L) := by
  have hc := collapse hr1 hs hL
  filter_upwards [hc, gam_ae_nonneg r] with t h1 h2
  rw [← (Au_UV hr1 hs hL h2).2, h1]

lemma sub_U (hr1 : 1 ≤ r) (hs : 0 < s) {L : ℝ} (hL : 0 ≤ L) : Sub r s (Ulim r s L) := by
  have hg := good_U hr1 hs hL
  refine ⟨hg.meas, ?_, hg.integrable hr1 hs, ?_, ?_⟩
  · intro a _ b _ hab
    exact le_of_tendsto_of_tendsto' (tendsto_U hr1 hs hL a) (tendsto_U hr1 hs hL b)
      fun k => ext_mono hr1 hs hL k _ hab
  · filter_upwards [U_eq hr1 hs hL] with t ht; rw [ht]; exact min_le_left _ _
  · have hne : ∀ᵐ t ∂gam r, t ≠ Au r s (Vlim r s L) L := by
      rw [ae_iff]; simpa using gam_singleton r _
    have hA : Au r s (Ulim r s L) L = Au r s (Vlim r s L) L := by
      refine integral_congr_ae ?_
      filter_upwards [collapse hr1 hs hL] with t ht; rw [ht]
    filter_upwards [U_eq hr1 hs hL, hne] with t h1 h2 hneg
    rw [h1]
    refine min_eq_left (not_lt.1 fun hlt => ?_)
    -- if `t > A(L)`, the value is `L`
    rw [hA] at hlt
    have h3 := tendsto_Au hr1 hs (fun k => good_ext hr1 hs hL k true)
      (ae_of_all (gam r) (tendsto_V hr1 hs hL)) (tendsto_const_nhds (x := L))
    have : L ≤ Ulim r s L t := by
      refine ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).2 (tendsto_U hr1 hs hL t)) ?_
      filter_upwards [h3.eventually (gt_mem_nhds hlt)] with k hk
      exact (le_RR hr1 hs hL (good_ext hr1 hs hL k true) ⟨by linarith, le_rfl⟩ t).2
        (hk.le.trans (le_max_left _ _))
    linarith

lemma A_L_ge (hr1 : 1 ≤ r) (hs : 0 < s) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ L : ℝ, 0 ≤ L →
    c₀ * L ^ s ≤ Au r s (Ulim r s L) L := by
  have := isProb_gam hr1
  obtain ⟨c₀, hc, -, hc0⟩ := exists_c0 hr1 hs
  refine ⟨c₀, hc, fun L hL => ?_⟩
  have hu := sub_U hr1 hs hL
  calc c₀ * L ^ s ≤ (gam r).real {t' | 0 ≤ Ulim r s L t'} * L ^ s :=
        mul_le_mul_of_nonneg_right (hc0 _ hu) (by positivity)
    _ = ∫ t', {t' | 0 ≤ Ulim r s L t'}.indicator (fun _ => L ^ s) t' ∂gam r := by
        rw [integral_indicator_const _ (measurableSet_le measurable_const hu.meas), smul_eq_mul]
    _ ≤ _ := by
        refine integral_mono ((integrable_const _).indicator
          (measurableSet_le measurable_const hu.meas)) (hu.int _) fun t' => ?_
        refine indicator_const_le (fun (h' : 0 ≤ Ulim r s L t') => ?_) (ppow_nonneg _ _)
        rw [← ppow_of_nonneg hL]; exact ppow_mono hs (by linarith)

/-- Every sequence of cutoffs has a subsequence along which the solutions converge to a
solution without cutoff. -/
lemma exists_subseq (hr1 : 1 ≤ r) (hs : 0 < s) {L : ℕ → ℝ} (hL0 : ∀ n, 0 ≤ L n)
    (hL : Tendsto L atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, Full r s v ∧
      ∀ᵐ t ∂gam r, Tendsto (fun n => Ulim r s (L (φ n)) t) atTop (𝓝 (v t)) := by
  have := isProb_gam hr1
  obtain ⟨K, hKm, hK1, hKi, hKd⟩ := exists_dom hr1 hs (p := s + 1) (by linarith)
  have hsub := fun n => sub_U hr1 hs (hL0 n)
  have hall : ∀ᵐ t ∂gam r, ∀ n, |Ulim r s (L n) t| ≤ K t :=
    ae_all_iff.2 fun n => hKd _ (hsub n)
  have hdense : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ t ∈ Set.Ico a b, 0 < t ∧
      ∀ n, |Ulim r s (L n) t| ≤ K t := by
    intro a b ha hab
    by_contra hcon
    push Not at hcon
    have h0 : ∀ᵐ t ∂gam r, t ≠ 0 := by rw [ae_iff]; simpa using gam_singleton r 0
    have h1 : gam r (Set.Ico a b) = 0 := by
      refine measure_mono_null (fun t ht => ?_) (ae_iff.1 (hall.and h0))
      rintro ⟨h2, h3⟩
      obtain ⟨n, hn⟩ := hcon t ht (lt_of_le_of_ne (ha.trans ht.1) (Ne.symm h3))
      exact absurd (h2 n) (not_le.2 hn)
    have h2 : (gam r).real (Set.Ici a) ≤ (gam r).real (Set.Ici b) := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      have : Set.Ici a ⊆ Set.Ico a b ∪ Set.Ici b := by
        intro x (hx : a ≤ x)
        by_cases h : x < b
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (not_lt.1 h)
      refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
      rw [h1, zero_add]
    rw [gam_Ici hr1 ha, gam_Ici hr1 (ha.trans hab.le)] at h2
    exact absurd h2 (not_le.2 (strictAntiOn_hr hr1 ha (ha.trans hab.le) hab))
  obtain ⟨φ, hφ, v, hvm, hvmono, C, hC, hconv⟩ := helly (u := fun n => Ulim r s (L n))
    (fun n => (hsub n).mono) (by
      intro t ht
      obtain ⟨a, ha, ha0, hKa⟩ := hdense 0 t le_rfl ht
      obtain ⟨b, hb, hb0, hKb⟩ := hdense t (t+1) ht.le (by linarith)
      refine ⟨K a + K b, fun n => ?_⟩
      have h1 := (hsub n).mono ha0 ht ha.2.le
      have h2 := (hsub n).mono ht hb0 hb.1
      have h3 := abs_le.1 (hKa n); have h4 := abs_le.1 (hKb n)
      have := hK1 a; have := hK1 b
      rw [abs_le]; constructor <;> linarith)
  have hCnull : ∀ᵐ t ∂gam r, t ∉ C := by
    rw [ae_iff]; simp only [not_not]
    change gam r C = 0
    rw [← Set.biUnion_of_singleton C]
    exact (measure_biUnion_null_iff hC).2 fun x _ => gam_singleton r x
  have h0 : ∀ᵐ t ∂gam r, t ≠ 0 := by rw [ae_iff]; simpa using gam_singleton r 0
  have hae : ∀ᵐ t ∂gam r, Tendsto (fun n => Ulim r s (L (φ n)) t) atTop (𝓝 (v t)) := by
    filter_upwards [hCnull, h0, gam_ae_nonneg r] with t h1 h2 h3
    exact hconv t (lt_of_le_of_ne h3 (Ne.symm h2)) h1
  have hvK : ∀ᵐ t ∂gam r, |v t| ≤ K t := by
    filter_upwards [hae, hall] with t h1 h2
    exact le_of_tendsto' h1.abs fun n => h2 _
  refine ⟨φ, hφ, v, ⟨hvm, hvmono, fun x => ?_, ?_⟩, hae⟩
  · refine (hKi.const_mul ((|x| + 1) ^ s)).mono'
      (((continuous_ppow hs).measurable.comp (hvm.const_add x)).aestronglyMeasurable) ?_
    filter_upwards [hvK] with t ht
    rw [Real.norm_of_nonneg (ppow_nonneg _ _)]
    exact ppow_dom hs (hK1 t) ht
  · obtain ⟨c₀, hc₀, hA⟩ := A_L_ge hr1 hs
    have hAinf : Tendsto (fun n => Au r s (Ulim r s (L (φ n))) (L (φ n))) atTop atTop := by
      refine tendsto_atTop_mono (fun n => hA _ (hL0 _)) ?_
      exact ((tendsto_rpow_atTop hs).comp (hL.comp hφ.tendsto_atTop)).const_mul_atTop hc₀
    have hall2 : ∀ᵐ t ∂gam r, ∀ n, Au r s (Ulim r s (L n)) (Ulim r s (L n) t)
        = min t (Au r s (Ulim r s (L n)) (L n)) := ae_all_iff.2 fun n => U_eq hr1 hs (hL0 n)
    filter_upwards [hae, hall2] with t h1 h2
    have h3 := tendsto_Au_dom hr1 hs hK1 hKi (fun n => (hsub (φ n)).meas)
      (fun n => hKd _ (hsub (φ n))) hae h1
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hAinf.eventually (eventually_ge_atTop t)] with n hn
    rw [h2, min_eq_left hn]

theorem exists_solution (hr1 : 1 ≤ r) (hs : 0 < s) : ∃ μ, IsSolution r s μ := by
  obtain ⟨φ, -, v, hv, -⟩ := exists_subseq hr1 hs (L := fun n : ℕ => (n:ℝ))
    (fun n => Nat.cast_nonneg n) tendsto_natCast_atTop_atTop
  exact ⟨_, hv.solution hr1 hs⟩

lemma double_map {u : ℝ → ℝ} (hr1 : 1 ≤ r) (hu : Measurable u) {q : ℝ} (hq : 0 < q)
    (hi : Integrable (fun x : ℝ × ℝ => ppow q (u x.1 + u x.2)) ((gam r).prod (gam r))) :
    ∫ x, ∫ y, ppow q (x + y) ∂((gam r).map u) ∂((gam r).map u)
      = ∫ x, ppow q (u x.1 + u x.2) ∂(gam r).prod (gam r) := by
  have := isProb_gam hr1
  have := isProb_map (r := r) hu
  have hc : ∀ x : ℝ, Measurable fun y => ppow q (x + y) := fun x =>
    (continuous_ppow hq).measurable.comp (measurable_const_add x)
  have hc2 : StronglyMeasurable fun x : ℝ × ℝ => ppow q (x.1 + x.2) :=
    ((continuous_ppow hq).comp (continuous_fst.add continuous_snd)).stronglyMeasurable
  rw [integral_map hu.aemeasurable (hc2.integral_prod_right (ν := (gam r).map u)
    |>.aestronglyMeasurable), integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact integral_map hu.aemeasurable (hc _).aestronglyMeasurable

lemma integrable_double (hr1 : 1 ≤ r) {q : ℝ} (hq : 0 < q) (hqs : q ≤ s + 1) {u K : ℝ → ℝ}
    (hK1 : ∀ t, 1 ≤ K t) (hKi : Integrable (fun t => K t ^ (s + 1)) (gam r))
    (hu : Measurable u) (huK : ∀ᵐ t ∂gam r, |u t| ≤ K t) :
    Integrable (fun x : ℝ × ℝ => ppow q (u x.1 + u x.2)) ((gam r).prod (gam r)) := by
  have := isProb_gam hr1
  have f1 := Measure.quasiMeasurePreserving_fst (μ := gam r) (ν := gam r) |>.ae huK
  have f2 := Measure.quasiMeasurePreserving_snd (μ := gam r) (ν := gam r) |>.ae huK
  refine (((hKi.comp_fst (gam r)).add (hKi.comp_snd (gam r))).const_mul (2 ^ (s+1))).mono'
    ((continuous_ppow hq).measurable.comp
      ((hu.comp measurable_fst).add (hu.comp measurable_snd))).aestronglyMeasurable ?_
  filter_upwards [f1, f2] with x h1 h2
  rw [Real.norm_of_nonneg (ppow_nonneg _ _)]
  have k1 := hK1 x.1; have k2 := hK1 x.2
  set M := max (K x.1) (K x.2)
  have hM : 1 ≤ M := k1.trans (le_max_left _ _)
  have h3 : u x.1 + u x.2 ≤ 2 * M := by
    have := le_abs_self (u x.1); have := le_abs_self (u x.2)
    have := le_max_left (K x.1) (K x.2); have := le_max_right (K x.1) (K x.2)
    linarith
  calc _ ≤ ppow q (2 * M) := ppow_mono hq h3
    _ = (2 * M) ^ q := ppow_of_nonneg (by positivity)
    _ ≤ (2 * M) ^ (s+1) := Real.rpow_le_rpow_of_exponent_le (by linarith) hqs
    _ = 2 ^ (s+1) * M ^ (s+1) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      simp only [Pi.add_apply]
      gcongr
      have b1 : 0 ≤ K x.1 ^ (s+1) := by positivity
      have b2 : 0 ≤ K x.2 ^ (s+1) := by positivity
      rcases max_cases (K x.1) (K x.2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        (change (max _ _) ^ _ ≤ _; rw [h]; linarith)

/-- As the cutoff tends to infinity, `E (X_λ + X_λ')_+^q → E (X + X')_+^q`. -/
theorem tendsto_double_U (hr1 : 1 ≤ r) (hs : 0 < s) {μ : Measure ℝ} (hμ : IsSolution r s μ)
    {q : ℝ} (hq : 0 < q) (hqs : q ≤ s + 1) :
    Tendsto (fun L => ∫ x, ppow q (Ulim r s L x.1 + Ulim r s L x.2) ∂(gam r).prod (gam r))
      atTop (𝓝 (∫ x, ∫ y, ppow q (x + y) ∂μ ∂μ)) := by
  obtain ⟨K, hKm, hK1, hKi, hKd⟩ := exists_dom hr1 hs (p := s + 1) (by linarith)
  refine tendsto_of_subseq_tendsto fun L hL => ?_
  have hL' : Tendsto (fun n => max (L n) 0) atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left _ _) hL
  obtain ⟨φ, hφ, v, hv, hconv⟩ := exists_subseq hr1 hs (fun n => le_max_right (L n) 0) hL'
  refine ⟨φ, ?_⟩
  rw [solution_unique hr1 hs hμ (hv.solution hr1 hs),
    double_map hr1 hv.meas hq (integrable_double hr1 hq hqs hK1 hKi hv.meas (hKd _ hv.sub))]
  refine (tendsto_double hr1 hq hqs hKm hK1 hKi
    (fun n => (sub_U hr1 hs (le_max_right (L (φ n)) 0)).meas)
    (fun n => hKd _ (sub_U hr1 hs (le_max_right (L (φ n)) 0))) hconv).congr' ?_
  filter_upwards [(hL.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 0)] with n hn
  have hn' : 0 ≤ L (φ n) := hn
  rw [max_eq_left hn']

/-- **Theorem 2**, first part. -/
theorem equationSolved : EquationSolved := by
  intro r s hr1 hs
  obtain ⟨μ, hμ⟩ := exists_solution hr1 hs
  refine ⟨⟨μ, hμ, fun ν hν => solution_unique hr1 hs hν hμ⟩, ?_⟩
  have := isProb_gam hr1
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr1
  obtain ⟨u, hu, rfl, -⟩ := hμ.exists_rep hr1 hs
  obtain ⟨c₀, hc, hc1, hc0⟩ := exists_c0 hr1 hs
  have hc' := hc0 u hu.sub
  set C : ℝ := r * 2 ^ r + r / c₀ * ((r + 1 : ℕ) * 2 ^ (r + 1)) with hC
  refine ⟨C, c₀ / 2, by positivity, by positivity, fun ν hν t ht => ?_⟩
  rw [solution_unique hr1 hs hν (hu.solution hr1 hs)]
  have hm : MeasurableSet {x : ℝ | t ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  rw [map_measureReal_apply hu.meas hm]
  have hAt : c₀ * t ^ s ≤ Au r s u t := by
    calc c₀ * t ^ s ≤ (gam r).real {t' | 0 ≤ u t'} * t ^ s :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = ∫ t', {t' | 0 ≤ u t'}.indicator (fun _ => t ^ s) t' ∂gam r := by
          rw [integral_indicator_const _ (measurableSet_le measurable_const hu.meas), smul_eq_mul]
      _ ≤ _ := by
          refine integral_mono ((integrable_const _).indicator
            (measurableSet_le measurable_const hu.meas)) (hu.int _) fun t' => ?_
          refine indicator_const_le (fun (h' : 0 ≤ u t') => ?_) (ppow_nonneg _ _)
          rw [← ppow_of_nonneg ht]; exact ppow_mono hs (by linarith)
  have hsub : u ⁻¹' {x | t ≤ |x|} ⊆ {t' | t ≤ u t'} ∪ {t' | u t' ≤ -t} := by
    intro t' (h : t ≤ |u t'|)
    rcases le_abs.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (show u t' ≤ -t by linarith)
  have hsol := hu.solution hr1 hs
  have e1 : (gam r).real {t' | t ≤ u t'} ≤ r * 2 ^ r * Real.exp (-(c₀ / 2) * t ^ s) := by
    have := hsol.eq t
    rw [map_measureReal_apply hu.meas measurableSet_Ici, Afun_map hu.meas hs] at this
    change (gam r).real (u ⁻¹' Set.Ici t) ≤ _
    rw [this]
    refine (hr_anti hr1 (by positivity) hAt).trans ((hr_le_exp r (by positivity)).trans_eq ?_)
    congr 2; ring
  have e2 : (gam r).real {t' | u t' ≤ -t}
      ≤ r / c₀ * ((r + 1 : ℕ) * 2 ^ (r + 1)) * Real.exp (-(c₀ / 2) * t ^ s) := by
    have h1 : (gam r).real {t' | u t' ≤ -t} ≤ (gam r).real {t' | t' ≤ Au r s u (-t)} := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hu.eq] with t' h' (h : u t' ≤ -t)
      have := hu.Au_mono hs h
      rw [h'] at this; exact this
    have h2 : (gam r).real {t' | t' ≤ Au r s u (-t)} ≤ Au r s u (-t) := by
      have h3 := one_sub_hr_le hr1 (Au_nonneg (r := r) (s := s) u (-t))
      rw [← gam_Ici hr1 (Au_nonneg _ _)] at h3
      refine le_trans ?_ h3
      rw [← probReal_compl_eq_one_sub measurableSet_Ici, Set.compl_Ici]
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      have : {t' | t' ≤ Au r s u (-t)} ⊆ {Au r s u (-t)} ∪ Set.Iio (Au r s u (-t)) := by
        intro x (hx : x ≤ _)
        rcases hx.eq_or_lt with h | h
        · exact Or.inl h
        · exact Or.inr h
      refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
      rw [gam_singleton, zero_add]
    refine h1.trans (h2.trans ((hu.sub.lower hr1 hs hc hc' ht).trans ?_))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hr_le_exp (r+1) (by positivity)).trans_eq ?_)
      (by positivity)
    congr 2; ring
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add e1 e2
    _ = _ := by rw [hC]; ring

end Tours
