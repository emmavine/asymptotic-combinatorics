module

public import Tours.Basic

/-!
# The equation with a cutoff (Section 2 of the article)

Random variables are functions of a variable `Γ` of law `γ_r = gam r`, whose survival function
is `h_r`. If `X = u(Γ)`, the law of `R X` is that of `RR u (Γ)`, where `RR u t` is the largest
`x ≤ L` with `A_u(x) ≤ t`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace Tours

/-- `A_u(x) = E (x + u(Γ))_+^s`. -/
noncomputable def Au (r : ℕ) (s : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t, ppow s (x + u t) ∂gam r

/-- The recursion with cutoff `L`. -/
noncomputable def RR (r : ℕ) (s L : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup {x | x ∈ Set.Icc (-L) L ∧ Au r s u x ≤ max t 0}

/-- Measurable with values in `[-L, L]`. -/
structure Good (L : ℝ) (u : ℝ → ℝ) : Prop where
  meas : Measurable u
  lo : ∀ t, -L ≤ u t
  hi : ∀ t, u t ≤ L

section
variable {r : ℕ} {s L : ℝ} (hr1 : 1 ≤ r) (hs : 0 < s) (hL : 0 ≤ L)

lemma Good.ppow_le {u : ℝ → ℝ} (hu : Good L u) (hs : 0 < s) (x t : ℝ) :
    ‖ppow s (x + u t)‖ ≤ ppow s (x + L) := by
  rw [Real.norm_of_nonneg (ppow_nonneg _ _)]
  exact ppow_mono hs (by linarith [hu.hi t])

include hr1 hs in
lemma Good.integrable {u : ℝ → ℝ} (hu : Good L u) (x : ℝ) :
    Integrable (fun t => ppow s (x + u t)) (gam r) := by
  have := isProb_gam hr1
  exact Integrable.of_bound (((continuous_ppow hs).measurable.comp
    (hu.meas.const_add x)).aestronglyMeasurable) _ (ae_of_all _ (hu.ppow_le hs x))

lemma Au_nonneg (u : ℝ → ℝ) (x : ℝ) : 0 ≤ Au r s u x := integral_nonneg fun _ => ppow_nonneg _ _

include hr1 hs in
/-- Joint convergence of `A_u(x)`. -/
lemma tendsto_Au {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {x : ℕ → ℝ} {y : ℝ} (hu : ∀ k, Good L (u k))
    (huv : ∀ᵐ t ∂gam r, Tendsto (fun k => u k t) atTop (𝓝 (v t)))
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun k => Au r s (u k) (x k)) atTop (𝓝 (Au r s v y)) := by
  have := isProb_gam hr1
  obtain ⟨K, hK⟩ := hx.bddAbove_range
  refine tendsto_integral_of_dominated_convergence (fun _ => ppow s (K + L)) (fun k => ?_)
    (integrable_const _) (fun k => ae_of_all _ fun t => ?_) ?_
  · exact ((hu k).integrable hr1 hs (x k)).aestronglyMeasurable
  · exact ((hu k).ppow_le hs _ _).trans (ppow_mono hs (by linarith [hK (Set.mem_range_self k)]))
  · filter_upwards [huv] with t ht
    exact ((continuous_ppow hs).tendsto _).comp (hx.add ht)

include hr1 hs in
lemma Good.continuous_Au {u : ℝ → ℝ} (hu : Good L u) : Continuous (Au r s u) :=
  continuous_iff_seqContinuous.2 fun _ _ hx =>
    tendsto_Au hr1 hs (fun _ => hu) (ae_of_all _ fun _ => tendsto_const_nhds) hx

include hr1 hs in
lemma Good.Au_mono {u v : ℝ → ℝ} (hu : Good L u) (hv : Good L v) (huv : ∀ t, u t ≤ v t)
    {x y : ℝ} (hxy : x ≤ y) : Au r s u x ≤ Au r s v y :=
  integral_mono (hu.integrable hr1 hs x) (hv.integrable hr1 hs y) fun t =>
    ppow_mono hs (add_le_add hxy (huv t))

include hs in
lemma Good.Au_bot {u : ℝ → ℝ} (hu : Good L u) : Au r s u (-L) = 0 := by
  unfold Au
  rw [show (fun t => ppow s (-L + u t)) = fun _ => 0 from
    funext fun t => ppow_of_nonpos hs (by linarith [hu.hi t])]
  simp

include hr1 hs hL in
lemma le_RR {u : ℝ → ℝ} (hu : Good L u) {x : ℝ} (hx : x ∈ Set.Icc (-L) L) (t : ℝ) :
    x ≤ RR r s L u t ↔ Au r s u x ≤ max t 0 := by
  set S := {x | x ∈ Set.Icc (-L) L ∧ Au r s u x ≤ max t 0} with hS
  have hne : S.Nonempty := ⟨-L, ⟨le_rfl, by linarith⟩, by rw [hu.Au_bot hs]; exact le_max_right _ _⟩
  have hbd : BddAbove S := ⟨L, fun y hy => hy.1.2⟩
  have hcl : IsClosed S :=
    isClosed_Icc.inter (isClosed_le (hu.continuous_Au hr1 hs) continuous_const)
  have hmem : sSup S ∈ S := hcl.csSup_mem hne hbd
  constructor
  · intro h
    exact (hu.Au_mono hr1 hs hu (fun _ => le_rfl) h).trans hmem.2
  · intro h; exact le_csSup hbd ⟨hx, h⟩

include hr1 hs hL in
lemma RR_mem {u : ℝ → ℝ} (hu : Good L u) (t : ℝ) : RR r s L u t ∈ Set.Icc (-L) L ∧
    Au r s u (RR r s L u t) ≤ max t 0 := by
  have hbot : -L ∈ Set.Icc (-L) L := ⟨le_rfl, by linarith⟩
  have h1 : -L ≤ RR r s L u t :=
    (le_RR hr1 hs hL hu hbot t).2 (by rw [hu.Au_bot hs]; exact le_max_right _ _)
  have h2 : RR r s L u t ≤ L := csSup_le ⟨-L, hbot, by rw [hu.Au_bot hs]; exact le_max_right _ _⟩
    fun y hy => hy.1.2
  exact ⟨⟨h1, h2⟩, (le_RR hr1 hs hL hu ⟨h1, h2⟩ t).1 le_rfl⟩

include hr1 hs hL in
lemma good_RR {u : ℝ → ℝ} (hu : Good L u) : Good L (RR r s L u) := by
  refine ⟨Monotone.measurable fun a b hab => ?_, fun t => (RR_mem hr1 hs hL hu t).1.1,
    fun t => (RR_mem hr1 hs hL hu t).1.2⟩
  obtain ⟨h1, h2⟩ := RR_mem hr1 hs hL hu a
  exact (le_RR hr1 hs hL hu h1 b).2 (h2.trans (max_le_max_right _ hab))

include hr1 hs hL in
lemma RR_anti {u v : ℝ → ℝ} (hu : Good L u) (hv : Good L v) (h : ∀ t, u t ≤ v t) (t : ℝ) :
    RR r s L v t ≤ RR r s L u t := by
  obtain ⟨h1, h2⟩ := RR_mem hr1 hs hL hv t
  exact (le_RR hr1 hs hL hu h1 t).2 ((hu.Au_mono hr1 hs hv h le_rfl).trans h2)

include hr1 hs hL in
lemma Au_RR {u : ℝ → ℝ} (hu : Good L u) {t : ℝ} (ht : 0 ≤ t) :
    Au r s u (RR r s L u t) = min t (Au r s u L) := by
  obtain ⟨h1, h2⟩ := RR_mem hr1 hs hL hu t
  rw [max_eq_left ht] at h2
  refine le_antisymm (le_min h2 (hu.Au_mono hr1 hs hu (fun _ => le_rfl) h1.2)) ?_
  have hivt := intermediate_value_Icc (show -L ≤ L by linarith)
    (hu.continuous_Au hr1 hs (r := r)).continuousOn
  obtain ⟨y, hy, hyt⟩ := hivt (show min t (Au r s u L) ∈ _ by
    rw [hu.Au_bot hs]; exact ⟨le_min ht (Au_nonneg _ _), min_le_right _ _⟩)
  rw [← hyt]
  refine hu.Au_mono hr1 hs hu (fun _ => le_rfl) ((le_RR hr1 hs hL hu hy t).2 ?_)
  rw [hyt, max_eq_left ht]; exact min_le_left _ _

include hr1 hs hL in
/-- The law of `RR u (Γ)`. -/
lemma law_RR {u : ℝ → ℝ} (hu : Good L u) {x : ℝ} (hx : x ∈ Set.Icc (-L) L) :
    (gam r).real {t | x ≤ RR r s L u t} = hr r (Au r s u x) := by
  rw [← gam_Ici hr1 (Au_nonneg _ _)]
  refine measureReal_congr ?_
  filter_upwards [gam_ae_nonneg r] with t ht
  exact (le_RR hr1 hs hL hu hx t).trans (by rw [max_eq_left ht]; rfl)

/-! ## The two extreme sequences -/

/-- The values at the root started from `-L` (`false`) or `L` (`true`) at depth `k`. -/
noncomputable def ext (r : ℕ) (s L : ℝ) : ℕ → Bool → ℝ → ℝ
  | 0, b => fun _ => if b then L else -L
  | k + 1, b => RR r s L (ext r s L k (!b))

include hr1 hs hL in
lemma good_ext (k : ℕ) (b : Bool) : Good L (ext r s L k b) := by
  induction k generalizing b with
  | zero =>
    refine ⟨measurable_const, fun t => ?_, fun t => ?_⟩ <;> cases b <;> simp [ext] <;> linarith
  | succ k ih => exact good_RR hr1 hs hL (ih _)

include hr1 hs hL in
lemma ext_le (k : ℕ) (t : ℝ) : ext r s L k false t ≤ ext r s L k true t := by
  induction k generalizing t with
  | zero => simp [ext]; linarith
  | succ k ih =>
    exact RR_anti hr1 hs hL (good_ext hr1 hs hL k _) (good_ext hr1 hs hL k _) ih t

include hr1 hs hL in
lemma ext_step (k : ℕ) : (∀ t, ext r s L k false t ≤ ext r s L (k+1) false t) ∧
    ∀ t, ext r s L (k+1) true t ≤ ext r s L k true t := by
  induction k with
  | zero =>
    exact ⟨fun t => (good_ext hr1 hs hL 1 false).lo t, fun t => (good_ext hr1 hs hL 1 true).hi t⟩
  | succ k ih =>
    exact ⟨RR_anti hr1 hs hL (good_ext hr1 hs hL (k+1) true) (good_ext hr1 hs hL k true) ih.2,
      RR_anti hr1 hs hL (good_ext hr1 hs hL k false) (good_ext hr1 hs hL (k+1) false) ih.1⟩

/-- The limit of the lower values. -/
noncomputable def Ulim (r : ℕ) (s L : ℝ) (t : ℝ) : ℝ := ⨆ k, ext r s L k false t
/-- The limit of the upper values. -/
noncomputable def Vlim (r : ℕ) (s L : ℝ) (t : ℝ) : ℝ := ⨅ k, ext r s L k true t

include hr1 hs hL in
lemma tendsto_U (t : ℝ) : Tendsto (fun k => ext r s L k false t) atTop (𝓝 (Ulim r s L t)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => (ext_step hr1 hs hL k).1 t)
    ⟨L, by rintro _ ⟨k, rfl⟩; exact (good_ext hr1 hs hL k _).hi t⟩

include hr1 hs hL in
lemma tendsto_V (t : ℝ) : Tendsto (fun k => ext r s L k true t) atTop (𝓝 (Vlim r s L t)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k => (ext_step hr1 hs hL k).2 t)
    ⟨-L, by rintro _ ⟨k, rfl⟩; exact (good_ext hr1 hs hL k _).lo t⟩

include hr1 hs hL in
lemma good_U : Good L (Ulim r s L) :=
  ⟨measurable_of_tendsto_metrizable (fun k => (good_ext hr1 hs hL k false).meas)
    (tendsto_pi_nhds.2 (tendsto_U hr1 hs hL)),
   fun t => ge_of_tendsto' (tendsto_U hr1 hs hL t) fun k => (good_ext hr1 hs hL k _).lo t,
   fun t => le_of_tendsto' (tendsto_U hr1 hs hL t) fun k => (good_ext hr1 hs hL k _).hi t⟩

include hr1 hs hL in
lemma good_V : Good L (Vlim r s L) :=
  ⟨measurable_of_tendsto_metrizable (fun k => (good_ext hr1 hs hL k true).meas)
    (tendsto_pi_nhds.2 (tendsto_V hr1 hs hL)),
   fun t => ge_of_tendsto' (tendsto_V hr1 hs hL t) fun k => (good_ext hr1 hs hL k _).lo t,
   fun t => le_of_tendsto' (tendsto_V hr1 hs hL t) fun k => (good_ext hr1 hs hL k _).hi t⟩

include hr1 hs hL in
lemma U_le_V (t : ℝ) : Ulim r s L t ≤ Vlim r s L t :=
  le_of_tendsto_of_tendsto' (tendsto_U hr1 hs hL t) (tendsto_V hr1 hs hL t)
    fun k => ext_le hr1 hs hL k t

include hr1 hs hL in
lemma Au_UV {t : ℝ} (ht : 0 ≤ t) :
    Au r s (Vlim r s L) (Ulim r s L t) = min t (Au r s (Vlim r s L) L) ∧
    Au r s (Ulim r s L) (Vlim r s L t) = min t (Au r s (Ulim r s L) L) := by
  constructor
  · refine tendsto_nhds_unique (tendsto_Au hr1 hs (fun k => good_ext hr1 hs hL k true)
      (ae_of_all _ (tendsto_V hr1 hs hL)) ((tendsto_add_atTop_iff_nat 1).2 (tendsto_U hr1 hs hL t)))
      ?_
    refine (tendsto_const_nhds.min (tendsto_Au hr1 hs (fun k => good_ext hr1 hs hL k true)
      (ae_of_all _ (tendsto_V hr1 hs hL)) tendsto_const_nhds)).congr fun k => ?_
    exact (Au_RR hr1 hs hL (good_ext hr1 hs hL k true) ht).symm
  · refine tendsto_nhds_unique (tendsto_Au hr1 hs (fun k => good_ext hr1 hs hL k false)
      (ae_of_all _ (tendsto_U hr1 hs hL)) ((tendsto_add_atTop_iff_nat 1).2 (tendsto_V hr1 hs hL t)))
      ?_
    refine (tendsto_const_nhds.min (tendsto_Au hr1 hs (fun k => good_ext hr1 hs hL k false)
      (ae_of_all _ (tendsto_U hr1 hs hL)) tendsto_const_nhds)).congr fun k => ?_
    exact (Au_RR hr1 hs hL (good_ext hr1 hs hL k false) ht).symm

/-- `E min(Γ, a)`, the function `H_r` of the article. -/
noncomputable def Hr (r : ℕ) (a : ℝ) : ℝ := ∫ t, min t a ∂gam r

include hr1 in
lemma integrable_min (a : ℝ) : Integrable (fun t => min t a) (gam r) := by
  have := isProb_gam hr1
  exact (integrable_id_gam hr1).inf (integrable_const a)

include hr1 in
lemma Hr_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : Hr r a < Hr r b := by
  have := isProb_gam hr1
  have hsub : 0 < ∫ t, (min t b - min t a) ∂gam r := by
    rw [integral_pos_iff_support_of_nonneg (fun t => sub_nonneg.2 (min_le_min_left _ hab.le))
      ((integrable_min hr1 b).sub (integrable_min hr1 a))]
    have h1 : Set.Ici b ⊆ Function.support fun t => min t b - min t a := by
      intro t (ht : b ≤ t)
      change min t b - min t a ≠ 0
      rw [min_eq_right ht, min_eq_right (hab.le.trans ht)]; linarith
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h2 := measure_mono_null h1 h0
    have h3 := gam_Ici hr1 (ha.trans hab.le)
    rw [measureReal_def, h2] at h3
    exact (hr_pos hr1 (ha.trans hab.le)).ne h3
  rw [integral_sub (integrable_min hr1 b) (integrable_min hr1 a)] at hsub
  exact sub_pos.1 hsub

include hr1 hs in
lemma swap_Au {u v : ℝ → ℝ} (hu : Good L u) (hv : Good L v) :
    ∫ t, Au r s u (v t) ∂gam r = ∫ t, Au r s v (u t) ∂gam r := by
  have := isProb_gam hr1
  unfold Au
  rw [integral_integral_swap]
  · simp_rw [add_comm]
  · refine Integrable.of_bound (C := ppow s (L + L)) ?_ (ae_of_all _ fun x => ?_)
    · exact ((continuous_ppow hs).measurable.comp
        ((hv.meas.comp measurable_fst).add (hu.meas.comp measurable_snd))).aestronglyMeasurable
    · change ‖ppow s (v x.1 + u x.2)‖ ≤ _
      rw [Real.norm_of_nonneg (ppow_nonneg _ _)]
      exact ppow_mono hs (add_le_add (hv.hi _) (hu.hi _))

include hr1 hs hL in
/-- **Lemma 2.1**: the two limits agree. -/
theorem collapse : ∀ᵐ t ∂gam r, Ulim r s L t = Vlim r s L t := by
  have := isProb_gam hr1
  have hU := good_U hr1 hs hL (L := L)
  have hV := good_V hr1 hs hL (L := L)
  have e1 : ∫ t, Au r s (Vlim r s L) (Ulim r s L t) ∂gam r = Hr r (Au r s (Vlim r s L) L) := by
    refine integral_congr_ae ?_
    filter_upwards [gam_ae_nonneg r] with t ht using (Au_UV hr1 hs hL ht).1
  have e2 : ∫ t, Au r s (Ulim r s L) (Vlim r s L t) ∂gam r = Hr r (Au r s (Ulim r s L) L) := by
    refine integral_congr_ae ?_
    filter_upwards [gam_ae_nonneg r] with t ht using (Au_UV hr1 hs hL ht).2
  rw [swap_Au hr1 hs hV hU, e2] at e1
  have hle : Au r s (Ulim r s L) L ≤ Au r s (Vlim r s L) L :=
    hU.Au_mono hr1 hs hV (U_le_V hr1 hs hL) le_rfl
  have heq : Au r s (Ulim r s L) L = Au r s (Vlim r s L) L := by
    rcases hle.eq_or_lt with h | h
    · exact h
    · exact absurd e1 (Hr_lt hr1 (Au_nonneg _ _) h).ne
  have h0 : ∫ t, (ppow s (L + Vlim r s L t) - ppow s (L + Ulim r s L t)) ∂gam r = 0 := by
    rw [integral_sub (hV.integrable hr1 hs L) (hU.integrable hr1 hs L)]
    exact sub_eq_zero.2 heq.symm
  rw [integral_eq_zero_iff_of_nonneg
    (fun t => sub_nonneg.2 (ppow_mono hs (add_le_add_right (U_le_V hr1 hs hL t) L)))
    ((hV.integrable hr1 hs L).sub (hU.integrable hr1 hs L))] at h0
  filter_upwards [h0] with t ht
  refine le_antisymm (U_le_V hr1 hs hL t) (not_lt.1 fun h => ?_)
  have := ppow_lt (s := s) hs (x := L + Ulim r s L t) (y := L + Vlim r s L t)
    (by linarith [hU.lo t]) (by linarith)
  simp only [Pi.zero_apply] at ht
  linarith

include hr1 hs hL in
/-- The fixed point: `P(X_λ ≥ x) = h_r(A(x))` on `[-L, L]`. -/
theorem law_U {x : ℝ} (hx : x ∈ Set.Icc (-L) L) :
    (gam r).real {t | x ≤ Ulim r s L t} = hr r (Au r s (Ulim r s L) x) := by
  have hU := good_U hr1 hs hL (L := L)
  have hV := good_V hr1 hs hL (L := L)
  have hA : Au r s (Ulim r s L) x = Au r s (Vlim r s L) x := by
    refine integral_congr_ae ?_
    filter_upwards [collapse hr1 hs hL] with t ht; rw [ht]
  rw [← gam_Ici hr1 (Au_nonneg _ _), hA]
  refine measureReal_congr ?_
  have hne : ∀ᵐ t ∂gam r, t ≠ Au r s (Vlim r s L) x := by
    rw [ae_iff]; simpa using gam_singleton r _
  filter_upwards [gam_ae_nonneg r, hne] with t ht hne
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hV.Au_mono hr1 hs hV (fun _ => le_rfl) (show x ≤ Ulim r s L t from h)
    rw [(Au_UV hr1 hs hL ht).1] at this
    exact this.trans (min_le_left _ _)
  · have hlt : Au r s (Vlim r s L) x < t := lt_of_le_of_ne h (Ne.symm hne)
    have h1 := tendsto_Au hr1 hs (fun k => good_ext hr1 hs hL k true)
      (ae_of_all (gam r) (tendsto_V hr1 hs hL)) (tendsto_const_nhds (x := x))
    refine ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).2 (tendsto_U hr1 hs hL t)) ?_
    filter_upwards [h1.eventually (gt_mem_nhds hlt)] with k hk
    exact (le_RR hr1 hs hL (good_ext hr1 hs hL k true) hx t).2 (hk.le.trans (le_max_left _ _))

end

end Tours
