module

public import Tours.Tails

/-!
# The equation without cutoff (Section 3)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace Tours

variable {r : ℕ} {s : ℝ}

/-! ## Limits of dominated sequences -/

lemma ppow_dom (hs : 0 < s) {B K x : ℝ} (hK : 1 ≤ K) (hx : |x| ≤ K) :
    ppow s (B + x) ≤ (|B| + 1) ^ s * K ^ (s + 1) := by
  have h1 : B + x ≤ (|B| + 1) * K := by
    have := le_abs_self B; have := le_abs_self x; have := abs_nonneg B
    nlinarith
  calc ppow s (B + x) ≤ ppow s ((|B| + 1) * K) := ppow_mono hs h1
    _ = (|B| + 1) ^ s * K ^ s := by
        rw [ppow_of_nonneg (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK (by linarith))
          (by positivity)

section
variable (hr1 : 1 ≤ r) (hs : 0 < s)

include hr1 hs in
/-- Joint convergence of `A_u(x)` under a common bound. -/
lemma tendsto_Au_dom {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {x : ℕ → ℝ} {y : ℝ} {K : ℝ → ℝ}
    (hK1 : ∀ t, 1 ≤ K t) (hKi : Integrable (fun t => K t ^ (s + 1)) (gam r))
    (hu : ∀ k, Measurable (u k)) (huK : ∀ k, ∀ᵐ t ∂gam r, |u k t| ≤ K t)
    (huv : ∀ᵐ t ∂gam r, Tendsto (fun k => u k t) atTop (𝓝 (v t)))
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun k => Au r s (u k) (x k)) atTop (𝓝 (Au r s v y)) := by
  have := isProb_gam hr1
  obtain ⟨B, hB⟩ := hx.bddAbove_range
  refine tendsto_integral_of_dominated_convergence (fun t => (|B| + 1) ^ s * K t ^ (s + 1))
    (fun k => ?_) (hKi.const_mul _) (fun k => ?_) ?_
  · exact ((continuous_ppow hs).measurable.comp ((hu k).const_add _)).aestronglyMeasurable
  · filter_upwards [huK k] with t ht
    rw [Real.norm_of_nonneg (ppow_nonneg _ _)]
    exact (ppow_mono hs (by linarith [hB (Set.mem_range_self k)])).trans
      (ppow_dom hs (hK1 t) ht)
  · filter_upwards [huv] with t ht
    exact ((continuous_ppow hs).tendsto _).comp (hx.add ht)

include hr1 in
/-- Convergence of `E (X + X')_+^q`. -/
lemma tendsto_double {q : ℝ} (hq : 0 < q) (hqs : q ≤ s + 1)
    {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {K : ℝ → ℝ}
    (hKm : Measurable K)
    (hK1 : ∀ t, 1 ≤ K t) (hKi : Integrable (fun t => K t ^ (s + 1)) (gam r))
    (hu : ∀ k, Measurable (u k)) (huK : ∀ k, ∀ᵐ t ∂gam r, |u k t| ≤ K t)
    (huv : ∀ᵐ t ∂gam r, Tendsto (fun k => u k t) atTop (𝓝 (v t))) :
    Tendsto (fun k => ∫ x, ppow q (u k x.1 + u k x.2) ∂(gam r).prod (gam r)) atTop
      (𝓝 (∫ x, ppow q (v x.1 + v x.2) ∂(gam r).prod (gam r))) := by
  have := isProb_gam hr1
  have f1 : ∀ {p : ℝ → Prop}, (∀ᵐ t ∂gam r, p t) → ∀ᵐ x ∂(gam r).prod (gam r), p x.1 :=
    fun h => Measure.quasiMeasurePreserving_fst.ae h
  have f2 : ∀ {p : ℝ → Prop}, (∀ᵐ t ∂gam r, p t) → ∀ᵐ x ∂(gam r).prod (gam r), p x.2 :=
    fun h => Measure.quasiMeasurePreserving_snd.ae h
  refine tendsto_integral_of_dominated_convergence
    (fun x => 2 ^ (s+1) * (K x.1 ^ (s + 1) + K x.2 ^ (s+1)))
    (fun k => ?_) ((hKi.comp_fst (gam r)).add (hKi.comp_snd (gam r)) |>.const_mul _)
    (fun k => ?_) ?_
  · exact ((continuous_ppow hq).measurable.comp
      (((hu k).comp measurable_fst).add ((hu k).comp measurable_snd))).aestronglyMeasurable
  · filter_upwards [f1 (huK k), f2 (huK k)] with x h1 h2
    rw [Real.norm_of_nonneg (ppow_nonneg _ _)]
    have k1 := hK1 x.1; have k2 := hK1 x.2
    set M := max (K x.1) (K x.2)
    have hM : 1 ≤ M := k1.trans (le_max_left _ _)
    have h3 : u k x.1 + u k x.2 ≤ 2 * M := by
      have := le_abs_self (u k x.1); have := le_abs_self (u k x.2)
      have := le_max_left (K x.1) (K x.2); have := le_max_right (K x.1) (K x.2)
      linarith
    calc _ ≤ ppow q (2 * M) := ppow_mono hq h3
      _ = (2 * M) ^ q := ppow_of_nonneg (by positivity)
      _ ≤ (2 * M) ^ (s+1) := Real.rpow_le_rpow_of_exponent_le (by linarith) hqs
      _ = 2 ^ (s+1) * M ^ (s+1) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by
        gcongr
        have b1 : 0 ≤ K x.1 ^ (s+1) := by positivity
        have b2 : 0 ≤ K x.2 ^ (s+1) := by positivity
        rcases max_cases (K x.1) (K x.2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          (change (max _ _) ^ _ ≤ _; rw [h]; linarith)
  · filter_upwards [f1 huv, f2 huv] with x h1 h2
    exact ((continuous_ppow hq).tendsto _).comp (h1.add h2)

end

lemma measurable_of_monoOn {v : ℝ → ℝ} (hv : MonotoneOn v (Set.Ioi 0)) (h0 : ∀ t ≤ 0, v t = 0) :
    Measurable v := by
  refine measurable_of_Ici fun x => ?_
  have : v ⁻¹' Set.Ici x = {t | 0 < t ∧ x ≤ v t} ∪ (Set.Iic 0 ∩ {t | x ≤ 0}) := by
    ext t
    by_cases ht : 0 < t
    · simp [ht]
    · simp [h0 t (not_lt.1 ht), ht, not_lt.1 ht]
  rw [this]
  refine MeasurableSet.union (Set.OrdConnected.measurableSet ⟨?_⟩)
    (measurableSet_Iic.inter (MeasurableSet.const _))
  rintro a ⟨ha, hxa⟩ b ⟨hb, _⟩ c ⟨hac, _⟩
  exact ⟨ha.trans_le hac, hxa.trans (hv ha (ha.trans_le hac) hac)⟩

/-! ## A selection theorem for nondecreasing functions -/

lemma helly {u : ℕ → ℝ → ℝ} (hmono : ∀ n, MonotoneOn (u n) (Set.Ioi 0))
    (hbd : ∀ t : ℝ, 0 < t → ∃ B, ∀ n, |u n t| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ → ℝ, Measurable v ∧ MonotoneOn v (Set.Ioi 0) ∧
      ∃ C : Set ℝ, C.Countable ∧ ∀ t, 0 < t → t ∉ C →
        Tendsto (fun n => u (φ n) t) atTop (𝓝 (v t)) := by
  classical
  have hbd' : ∀ q : ℚ, ∃ B, ∀ n, |if (0:ℝ) < q then u n q else 0| ≤ B := by
    intro q
    by_cases hq : (0:ℝ) < q
    · obtain ⟨B, hB⟩ := hbd q hq; exact ⟨B, fun n => by rw [if_pos hq]; exact hB n⟩
    · exact ⟨0, fun n => by rw [if_neg hq]; simp⟩
  choose B hB using hbd'
  have hcomp : IsCompact (Set.pi Set.univ fun q : ℚ => Set.Icc (-B q) (B q)) :=
    isCompact_univ_pi fun q => isCompact_Icc
  obtain ⟨ℓ, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq
    (x := fun n (q : ℚ) => if (0:ℝ) < q then u n q else 0)
    (fun n q _ => abs_le.1 (hB q n))
  have hℓ : ∀ q : ℚ, (0:ℝ) < q → Tendsto (fun n => u (φ n) q) atTop (𝓝 (ℓ q)) := by
    intro q hq
    have := (tendsto_pi_nhds.1 hlim) q
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, if_pos hq]
  have hℓm : ∀ p q : ℚ, (0:ℝ) < p → p ≤ q → ℓ p ≤ ℓ q := by
    intro p q hp hpq
    have hpq' : (p:ℝ) ≤ q := by exact_mod_cast hpq
    exact le_of_tendsto_of_tendsto' (hℓ p hp) (hℓ q (hp.trans_le hpq')) fun n =>
      hmono _ hp (hp.trans_le hpq') hpq'
  set S : ℝ → Set ℝ := fun t => {y | ∃ q : ℚ, (0:ℝ) < q ∧ (q:ℝ) < t ∧ y = ℓ q} with hS
  have hSne : ∀ t, 0 < t → (S t).Nonempty := by
    intro t ht
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn ht
    exact ⟨_, q, h1, h2, rfl⟩
  have hSle : ∀ t : ℝ, ∀ q' : ℚ, 0 < t → t ≤ q' → ∀ y ∈ S t, y ≤ ℓ q' := by
    rintro t q' ht hq' y ⟨q, h1, h2, rfl⟩
    have h3 : (q:ℝ) ≤ q' := (h2.trans_le hq').le
    exact hℓm q q' h1 (by exact_mod_cast h3)
  have hSbd : ∀ t, 0 < t → BddAbove (S t) := by
    intro t ht
    obtain ⟨q, h1, -⟩ := exists_rat_btwn (show t < t + 1 by linarith)
    exact ⟨ℓ q, hSle t q ht h1.le⟩
  set v : ℝ → ℝ := fun t => if 0 < t then sSup (S t) else 0 with hv
  have hvm : MonotoneOn v (Set.Ioi 0) := by
    intro a (ha : 0 < a) b (hb : 0 < b) hab
    simp only [hv, if_pos ha, if_pos hb]
    refine csSup_le_csSup (hSbd b hb) (hSne a ha) ?_
    rintro y ⟨q, h1, h2, rfl⟩; exact ⟨q, h1, h2.trans_le hab, rfl⟩
  refine ⟨φ, hφ, v, ?_, hvm, _, hvm.countable_not_continuousWithinAt, fun t ht hc => ?_⟩
  · exact measurable_of_monoOn hvm fun t ht => if_neg (not_lt.2 ht)
  · have hcont : ContinuousWithinAt v (Set.Ioi 0) t := by
      by_contra h; exact hc ⟨ht, h⟩
    have hcont' : ContinuousAt v t := hcont.continuousAt (Ioi_mem_nhds ht)
    rw [tendsto_order]
    constructor
    · intro a ha
      have : v t = sSup (S t) := by simp only [hv, if_pos ht]
      rw [this] at ha
      obtain ⟨y, ⟨q, h1, h2, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (hSne t ht) ha
      filter_upwards [(hℓ q h1).eventually (lt_mem_nhds hy)] with n hn
      exact hn.trans_le (hmono _ h1 ht h2.le)
    · intro a ha
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
        (hcont'.eventually (gt_mem_nhds ha))
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show t < t + ε/2 by linarith)
      have hq0 : (0:ℝ) < q := ht.trans h1
      have h3 : v (t + ε/2) < a := hball (by
        rw [Real.dist_eq, show t + ε/2 - t = ε/2 by ring, abs_of_pos (by linarith)]; linarith)
      have h4 : ℓ q ≤ v (t + ε/2) := by
        simp only [hv, if_pos (show 0 < t + ε/2 by linarith)]
        exact le_csSup (hSbd _ (by linarith)) ⟨q, hq0, h2, rfl⟩
      filter_upwards [(hℓ q hq0).eventually (gt_mem_nhds (h4.trans_lt h3))] with n hn
      exact (hmono _ ht hq0 h1.le).trans_lt hn

/-! ## Solutions as functions of the Gamma variable -/

/-- A solution of the equation, as a function of the Gamma variable. -/
structure Full (r : ℕ) (s : ℝ) (u : ℝ → ℝ) : Prop where
  meas : Measurable u
  mono : MonotoneOn u (Set.Ioi 0)
  int : ∀ x, Integrable (fun t => ppow s (x + u t)) (gam r)
  eq : ∀ᵐ t ∂gam r, Au r s u (u t) = t

lemma Full.sub {u : ℝ → ℝ} (h : Full r s u) : Sub r s u :=
  ⟨h.meas, h.mono, h.int, h.eq.mono fun _ h => h.le, h.eq.mono fun _ h _ => h⟩

lemma Afun_map {u : ℝ → ℝ} (hu : Measurable u) (hs : 0 < s) (x : ℝ) :
    Afun s ((gam r).map u) x = Au r s u x := by
  unfold Afun Au
  rw [integral_map hu.aemeasurable]
  exact ((continuous_ppow hs).measurable.comp (measurable_const_add x)).aestronglyMeasurable

lemma Full.Au_mono {u : ℝ → ℝ} (h : Full r s u) (hs : 0 < s) : Monotone (Au r s u) :=
  fun x y hxy => integral_mono (h.int x) (h.int y) fun t => ppow_mono hs (by linarith)

lemma isProb_map [IsProbabilityMeasure (gam r)] {u : ℝ → ℝ} (hu : Measurable u) :
    IsProbabilityMeasure ((gam r).map u) :=
  ⟨by rw [Measure.map_apply hu MeasurableSet.univ]; simp⟩

lemma Full.solution (hr1 : 1 ≤ r) (hs : 0 < s) {u : ℝ → ℝ} (h : Full r s u) :
    IsSolution r s ((gam r).map u) := by
  have := isProb_gam hr1
  refine ⟨isProb_map h.meas, fun x => ?_, fun x => ?_⟩
  · rw [integrable_map_measure _ h.meas.aemeasurable]
    · exact h.int x
    · exact ((continuous_ppow hs).measurable.comp (measurable_const_add x)).aestronglyMeasurable
  · rw [Afun_map h.meas hs, map_measureReal_apply h.meas measurableSet_Ici,
      ← gam_Ici hr1 (Au_nonneg _ _)]
    refine measureReal_congr ?_
    have hne : ∀ᵐ t ∂gam r, t ≠ Au r s u x := by
      rw [ae_iff]; simpa using gam_singleton r _
    filter_upwards [h.eq, hne] with t ht hne
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have := h.Au_mono hs (show x ≤ u t from hx)
      rw [ht] at this; exact this
    · by_contra hc
      have := h.Au_mono hs (show u t ≤ x from (not_le.1 hc).le)
      rw [ht] at this
      exact hne (le_antisymm this hx)

lemma Afun_mono {μ : Measure ℝ} (h : IsSolution r s μ) (hs : 0 < s) : Monotone (Afun s μ) :=
  fun x y hxy => integral_mono (h.integrable x) (h.integrable y) fun t =>
    ppow_mono hs (by linarith)

/-- Every solution has a regular representation. -/
lemma IsSolution.exists_rep (hr1 : 1 ≤ r) (hs : 0 < s) {μ : Measure ℝ} (h : IsSolution r s μ) :
    ∃ u : ℝ → ℝ, Full r s u ∧ μ = (gam r).map u ∧ ContinuousOn u (Set.Ioi 0) ∧
      (∀ t, 0 < t → Au r s u (u t) = t) ∧ (∀ x, ∃ t, 0 < t ∧ u t = x) := by
  have := h.prob
  have := isProb_gam hr1
  have hnn : ∀ x, 0 ≤ Afun s μ x := fun x => integral_nonneg fun _ => ppow_nonneg _ _
  have hpos : ∀ x, 0 < μ.real (Set.Ici x) := fun x => by rw [h.eq]; exact hr_pos hr1 (hnn x)
  have hcont : Continuous (Afun s μ) := by
    refine continuous_iff_seqContinuous.2 fun x y hx => ?_
    obtain ⟨B, hB⟩ := hx.bddAbove_range
    refine tendsto_integral_of_dominated_convergence (fun t => ppow s (B + t))
      (fun k => (h.integrable _).aestronglyMeasurable) (h.integrable B)
      (fun k => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · rw [Real.norm_of_nonneg (ppow_nonneg _ _)]
      exact ppow_mono hs (by linarith [hB (Set.mem_range_self k)])
    · exact ((continuous_ppow hs).tendsto _).comp (hx.add_const t)
  have hstrict : StrictMono (Afun s μ) := by
    intro x y hxy
    have h1 : 0 < ∫ t, (ppow s (y + t) - ppow s (x + t)) ∂μ := by
      rw [integral_pos_iff_support_of_nonneg
        (fun t => sub_nonneg.2 (ppow_mono hs (by linarith)))
        ((h.integrable y).sub (h.integrable x))]
      have hsub : Set.Ici (-y + 1) ⊆ Function.support fun t => ppow s (y + t) - ppow s (x + t) := by
        intro t (ht : -y + 1 ≤ t)
        have := ppow_lt (s := s) hs (x := x + t) (y := y + t) (by linarith) (by linarith)
        exact (sub_pos.2 this).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      exact (ENNReal.toReal_pos_iff.1 (hpos _)).1
    rw [integral_sub (h.integrable y) (h.integrable x)] at h1
    exact sub_pos.1 h1
  have hgt : ∀ x, 0 < Afun s μ x := fun x => (hnn (x - 1)).trans_lt (hstrict (by linarith))
  -- the range is `(0, ∞)`
  have htop : Tendsto (Afun s μ) atTop atTop := by
    have h1 : ∀ x, 0 ≤ x → μ.real (Set.Ici 0) * x ^ s ≤ Afun s μ x := by
      intro x hx
      calc _ = ∫ t, (Set.Ici (0:ℝ)).indicator (fun _ => x ^ s) t ∂μ := by
            rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul]
        _ ≤ _ := by
            refine integral_mono ((integrable_const _).indicator measurableSet_Ici)
              (h.integrable x) fun t => ?_
            refine indicator_const_le (fun (ht : 0 ≤ t) => ?_) (ppow_nonneg _ _)
            rw [← ppow_of_nonneg hx]; exact ppow_mono hs (by linarith)
    refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop hs).const_mul_atTop (hpos 0))
    filter_upwards [eventually_ge_atTop 0] with x hx using h1 x hx
  have hbot : Tendsto (fun n : ℕ => Afun s μ (-(n:ℝ))) atTop (𝓝 0) := by
    have h0 : (0:ℝ) = ∫ _t, (0:ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun t => ppow s (0 + t))
      (fun k => (h.integrable _).aestronglyMeasurable) (h.integrable 0)
      (fun k => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · rw [Real.norm_of_nonneg (ppow_nonneg _ _)]
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      exact ppow_mono hs (by linarith)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈t⌉₊] with n hn
      exact (ppow_of_nonpos hs (by linarith [Nat.ceil_le.1 hn])).symm
  set f : ℝ → Set.Ioi (0:ℝ) := fun x => ⟨Afun s μ x, hgt x⟩ with hf
  have hfs : StrictMono f := fun x y hxy => hstrict hxy
  have hfsurj : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨n, hn⟩ := (hbot.eventually (gt_mem_nhds (show (0:ℝ) < t from ht))).exists
    obtain ⟨y, hy⟩ := (htop.eventually (eventually_ge_atTop t)).exists
    have hle : -(n:ℝ) ≤ y := by
      by_contra hc
      exact absurd (hstrict (not_le.1 hc)) (not_lt.2 (hn.le.trans hy))
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hn.le, hy⟩
    exact ⟨x, Subtype.ext hx⟩
  set e := hfs.orderIsoOfSurjective f hfsurj with he
  have hea : ∀ x, ((e x : Set.Ioi (0:ℝ)) : ℝ) = Afun s μ x := fun x => rfl
  set u : ℝ → ℝ := fun t => if ht : 0 < t then e.symm ⟨t, ht⟩ else 0 with hu
  have hu1 : ∀ t (ht : 0 < t), Afun s μ (u t) = t := by
    intro t ht
    simp only [hu, dif_pos ht]
    rw [← hea, OrderIso.apply_symm_apply]
  have hle : ∀ x t, 0 < t → (x ≤ u t ↔ Afun s μ x ≤ t) := by
    intro x t ht
    rw [← hstrict.le_iff_le, hu1 t ht]
  have hmono : MonotoneOn u (Set.Ioi 0) := by
    intro a (ha : 0 < a) b (hb : 0 < b) hab
    rw [hle _ _ hb, hu1 a ha]; exact hab
  have hmeas : Measurable u := by
    refine measurable_of_Ici fun x => ?_
    have : u ⁻¹' Set.Ici x = (Set.Ioi 0 ∩ Set.Ici (Afun s μ x)) ∪ (Set.Iic 0 ∩ {t | x ≤ 0}) := by
      ext t
      by_cases ht : 0 < t
      · simp [hle x t ht, ht]
      · have : u t = 0 := by simp only [hu, dif_neg ht]
        simp [this, ht, not_lt.1 ht]
    rw [this]
    exact (measurableSet_Ioi.inter measurableSet_Ici).union
      (measurableSet_Iic.inter (MeasurableSet.const _))
  have hgpos : ∀ᵐ t ∂gam r, 0 < t := by
    have h0 : ∀ᵐ t ∂gam r, t ≠ 0 := by rw [ae_iff]; simpa using gam_singleton r 0
    filter_upwards [gam_ae_nonneg r, h0] with t h1 h2 using lt_of_le_of_ne h1 (Ne.symm h2)
  have hlaw : μ = (gam r).map u := by
    have := isProb_map (r := r) hmeas
    refine Measure.ext_of_Ici _ _ fun x => ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    change μ.real _ = ((gam r).map u).real _
    rw [h.eq, map_measureReal_apply hmeas measurableSet_Ici, ← gam_Ici hr1 (hnn x)]
    refine measureReal_congr ?_
    filter_upwards [hgpos] with t ht
    exact (hle x t ht).symm
  have hAA : ∀ x, Au r s u x = Afun s μ x := fun x => by rw [← Afun_map hmeas hs, ← hlaw]
  refine ⟨u, ⟨hmeas, hmono, fun x => ?_, ?_⟩, hlaw, ?_, fun t ht => ?_, fun x => ?_⟩
  · have := h.integrable x
    rw [hlaw, integrable_map_measure _ hmeas.aemeasurable] at this
    · exact this
    · exact ((continuous_ppow hs).measurable.comp (measurable_const_add x)).aestronglyMeasurable
  · filter_upwards [hgpos] with t ht; rw [hAA, hu1 t ht]
  · rw [continuousOn_iff_continuous_restrict]
    have : (Set.Ioi (0:ℝ)).domRestrict u = e.symm := by
      ext ⟨t, ht⟩
      exact dif_pos ht
    rw [this]; exact e.symm.continuous
  · rw [hAA, hu1 t ht]
  · refine ⟨Afun s μ x, hgt x, hstrict.injective ?_⟩
    rw [hu1 _ (hgt x)]

end Tours
