module

public import BoundedDegree.Local.Core.Price.Coef.Gen

@[expose] public section

/-!
# Generic facts: factorisation and degrees, smallness, derivatives, jets
-/

namespace BoundedDegree.Local.Core.Coef

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Cum BoundedDegree.Local Filter
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ} {α : Type*} [Fintype α] (s : Sys N α)

/-- Items which separate the sites give a zero cumulant. -/
lemma Sys.cum_split {n : ℕ} (f : Fin n → α) (P : Fin n → Prop) (h1 : ∃ i, P i) (h2 : ∃ i, ¬P i)
    (h : ∀ w, (∀ i, P i → s.e (f i) w = 0) ∨ ∀ i, ¬P i → s.e (f i) w = 0) :
    cum (Mf s.Mm f) univ = 0 := by
  have key : ∀ B : Finset (Fin n), Mf s.Mm f B = ∏ w, s.mu w (∑ i ∈ B, s.e (f i) w) := by
    intro B
    unfold Mf Sys.Mm
    refine prod_congr rfl fun w _ => ?_
    rw [Multiset.map_map]
    rfl
  obtain ⟨i1, hi1⟩ := h1
  obtain ⟨i2, hi2⟩ := h2
  refine cum_eq_zero_of_factor (Mf s.Mm f) (Mf_empty s.Mm_zero f) P univ (fun B _ => ?_)
    ⟨i1, mem_filter.2 ⟨mem_univ _, hi1⟩⟩ ⟨i2, mem_filter.2 ⟨mem_univ _, hi2⟩⟩
  rw [key, key, key, ← prod_mul_distrib]
  refine prod_congr rfl fun w _ => ?_
  rw [← sum_filter_add_sum_filter_not B P]
  rcases h w with h | h
  · rw [sum_eq_zero fun i hi => h i (mem_filter.1 hi).2, s.mu_zero, zero_add, one_mul]
  · rw [sum_eq_zero (s := B.filter fun i => ¬P i) fun i hi => h i (mem_filter.1 hi).2,
      s.mu_zero, add_zero, mul_one]

/-- No site carries exactly one power. -/
lemma Sys.cum_deg {n : ℕ} (f : Fin n → α) (hk : cum (Mf s.Mm f) univ ≠ 0) (w : Fin N) :
    ∑ i, s.e (f i) w ≠ 1 := by
  refine of_cum_ne_zero (Mf s.Mm f) (fun B => ∀ w, ∑ i ∈ B, s.e (f i) w ≠ 1) (fun B hB w hw => ?_)
    (fun B C hd hB hC w => ?_) univ hk w
  · refine hB ?_
    unfold Mf Sys.Mm
    refine prod_eq_zero (mem_univ w) ?_
    have : ((B.val.map f).map fun i => s.e i w).sum = 1 := by
      rw [Multiset.map_map]
      exact hw
    rw [this, s.mu_one]
  · rw [sum_union hd]
    have := hB w
    have := hC w
    omega

lemma Sys.EE_near : ∃ δ > (0 : ℝ), ∀ w : α → ℂ, ∑ i, ‖w i‖ ≤ δ → ∀ z : ℂ, ‖z‖ ≤ 2 →
    ‖s.EE w z - 1‖ ≤ 1 / 2 := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) (2 * π)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  have hM : ∀ i, ∃ M, ∀ φ ∈ Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) (2 * π), ‖s.obs i φ‖ ≤ M :=
    fun i => hK.exists_bound_of_continuousOn (s.cobs i).continuousOn
  choose M hM using hM
  set B : ℝ := ∑ i, |M i| with hB
  have B0 : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  set Z : ℝ := ∫ φ, ‖s.P φ‖ ∂(Measure.pi fun _ => arc) with hZ
  have Z0 : 0 ≤ Z := integral_nonneg fun _ => norm_nonneg _
  have hPi : Integrable s.P (Measure.pi fun _ => arc) := integrable_cube s.cP
  have P1 : ∫ φ, s.P φ ∂(Measure.pi fun _ => arc) = 1 := by
    have := s.integral_mono (n := 0) Fin.elim0
    simp only [univ_eq_empty, prod_empty, mul_one] at this
    rw [this, Mf_empty s.Mm_zero]
  refine ⟨1 / (8 * (B + 1) * (Z + 1)), by positivity, fun w hw z hz => ?_⟩
  set X : (Fin N → ℝ) → ℂ := fun φ => ∑ i, w i * s.obs i φ with hX
  have cX : Continuous X := continuous_finsetSum _ fun i _ => continuous_const.mul (s.cobs i)
  set c : ℝ := 2 * (B * (1 / (8 * (B + 1) * (Z + 1)))) with hc
  have hsm : ∀ φ ∈ Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) (2 * π),
      ‖z * X φ‖ ≤ c := by
    intro φ hφ
    have h1 : ‖X φ‖ ≤ B * (1 / (8 * (B + 1) * (Z + 1))) := by
      refine (norm_sum_le _ _).trans ?_
      have h2 : ∀ i ∈ (univ : Finset α), ‖w i * s.obs i φ‖ ≤ ‖w i‖ * B := by
        intro i _
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left (((hM i φ hφ).trans (le_abs_self _)).trans ?_) (norm_nonneg _)
        exact single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (mem_univ i)
      refine (sum_le_sum h2).trans ?_
      rw [← sum_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hw B0
    rw [norm_mul, hc]
    exact mul_le_mul hz h1 (norm_nonneg _) zero_le_two
  have hc1 : c ≤ 1 := by
    rw [hc, mul_one_div, mul_div_assoc', div_le_one (by positivity)]
    nlinarith only [B0, Z0, mul_nonneg B0 Z0]
  have e : s.EE w z - 1 = ∫ φ, s.P φ * (cexp (z * X φ) - 1) ∂(Measure.pi fun _ => arc) := by
    have i1 : Integrable (fun φ => s.P φ * cexp (z * X φ)) (Measure.pi fun _ => arc) :=
      integrable_cube (s.cP.mul (continuous_const.mul cX).cexp)
    simp only [mul_sub, mul_one]
    rw [integral_sub i1 hPi, P1]
    rfl
  rw [e]
  refine (norm_integral_le_of_norm_le (g := fun φ => ‖s.P φ‖ * (2 * c)) (hPi.norm.mul_const _)
    (ae_cube.mono fun φ hφ => ?_)).trans ?_
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (Complex.norm_exp_sub_one_le ((hsm φ hφ).trans hc1)).trans ?_
    exact mul_le_mul_of_nonneg_left (hsm φ hφ) zero_le_two
  · rw [integral_mul_const, ← hZ, hc]
    have : Z * (2 * (2 * (B * (1 / (8 * (B + 1) * (Z + 1))))))
        = (Z * B) / (2 * ((B + 1) * (Z + 1))) := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith only [B0, Z0, mul_nonneg B0 Z0]

/-- Differentiation under the integral of an exponential. -/
lemma hasDerivAt_intExp {F g : (Fin N → ℝ) → ℂ} (cF : Continuous F) (cg : Continuous g) (z : ℂ) :
    HasDerivAt (fun y => ∫ φ, F φ * cexp (y * g φ) ∂(Measure.pi fun _ => arc))
      (∫ φ, F φ * (g φ * cexp (z * g φ)) ∂(Measure.pi fun _ => arc)) z := by
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  have hK : IsCompact ((Metric.closedBall z 1) ×ˢ
      (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) (2 * π))) :=
    (isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have cG : Continuous fun p : ℂ × (Fin N → ℝ) => F p.2 * (g p.2 * cexp (p.1 * g p.2)) :=
    (cF.comp continuous_snd).mul ((cg.comp continuous_snd).mul
      (continuous_fst.mul (cg.comp continuous_snd)).cexp)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn cG.continuousOn
  have cE : ∀ y : ℂ, Continuous fun φ => F φ * cexp (y * g φ) := fun y =>
    cF.mul (continuous_const.mul cg).cexp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Measure.pi fun _ : Fin N => arc)
    (F := fun y φ => F φ * cexp (y * g φ)) (F' := fun y φ => F φ * (g φ * cexp (y * g φ)))
    (bound := fun _ => B) (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun y => (cE y).aestronglyMeasurable) (integrable_cube (cE z))
    (cF.mul (cg.mul (continuous_const.mul cg).cexp)).aestronglyMeasurable
    (ae_cube.mono fun φ hφ y hy => ?_) (integrable_const B) (ae_of_all _ fun φ y _ => ?_)).2
  · exact hB (y, φ) ⟨Metric.ball_subset_closedBall hy, hφ⟩
  · have := (((hasDerivAt_id y).mul_const (g φ)).cexp).const_mul (F φ)
    simp only [id, one_mul] at this
    refine this.congr_deriv ?_
    ring

/-- Two analytic functions which agree to order `L + 1` have the same jet of order `L`. -/
lemma jet_eq (f g : ℂ → ℂ) {r C : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) {L : ℕ}
    (h : ∀ t : ℂ, ‖t‖ < r → ‖f t - g t‖ ≤ C * ‖t‖ ^ (L + 1)) {q : ℕ} (hq : q ≤ L) :
    iteratedDeriv q f 0 = iteratedDeriv q g 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have cf : ContDiffAt ℂ q f 0 := (hf.analyticAt (Metric.isOpen_ball.mem_nhds h0)).contDiffAt
  have cg : ContDiffAt ℂ q g 0 := (hg.analyticAt (Metric.isOpen_ball.mem_nhds h0)).contDiffAt
  rw [← sub_eq_zero, ← iteratedDeriv_sub cf cg]
  have bound : ∀ ρ : ℝ, 0 < ρ → ρ < r → ρ ≤ 1 →
      ‖iteratedDeriv q (f - g) 0‖ ≤ (q.factorial * |C|) * ρ := by
    intro ρ ρ0 ρr ρ1
    have hcl : DiffContOnCl ℂ (f - g) (Metric.ball 0 ρ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ ρ0.ne']
      exact (hf.sub hg).mono (Metric.closedBall_subset_ball ρr)
    have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q ρ0 hcl (C := |C| * ρ ^ (L + 1))
      fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz
        refine (h z (hz ▸ ρr)).trans ?_
        rw [hz]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    refine this.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : ρ ^ (L + 1) ≤ ρ ^ (q + 1) := pow_le_pow_of_le_one ρ0.le ρ1 (by omega)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (q.factorial : ℝ) * |C| by positivity)
    refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring)))
  have lim : Tendsto (fun ρ : ℝ => (q.factorial * |C|) * ρ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ρ : ℝ => (q.factorial * |C|) * ρ) (𝓝 0) (𝓝 ((q.factorial * |C|) * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ‖iteratedDeriv q (f - g) 0‖ ≤ (q.factorial * |C|) * ρ := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min r 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hr one_pos))
    filter_upwards [h1, self_mem_nhdsWithin] with ρ hρ ρ0
    exact bound ρ ρ0 (hρ.trans_le (min_le_left _ _)) (hρ.le.trans (min_le_right _ _))
  exact norm_le_zero_iff.1 (ge_of_tendsto lim hev)

/-- Term by term derivatives of a normally convergent series whose terms vanish to growing order. -/
lemma iteratedDeriv_series (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (u : ℕ → ℝ)
    (hu : Summable u) (hF : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ n, ∀ t ∈ Metric.ball (0 : ℂ) r, ‖F n t‖ ≤ u n)
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) r, HasSum (fun n => F n t) (f t))
    (q M : ℕ) (hv : ∀ n, M ≤ n → iteratedDeriv q (F n) 0 = 0) :
    iteratedDeriv q f 0 = ∑ n ∈ range M, iteratedDeriv q (F n) 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have cd : ∀ (n q : ℕ), Differentiable ℂ (iteratedDeriv q (F n)) := by
    intro n q
    have : ContDiff ℂ (q + 1 : ℕ) (F n) := (hF n).contDiff
    exact this.differentiable_iteratedDeriv q (by exact_mod_cast Nat.lt_succ_self q)
  have key : ∀ q : ℕ, TendstoLocallyUniformlyOn (fun K t => ∑ n ∈ range K, iteratedDeriv q (F n) t)
      (iteratedDeriv q f) atTop (Metric.ball 0 r) := by
    intro q
    induction q with
    | zero =>
      have h1 := tendstoUniformlyOn_tsum_nat hu (f := F) (s := Metric.ball (0 : ℂ) r)
        fun n t ht => hb n t ht
      have h2 := h1.tendstoLocallyUniformlyOn.congr_right (g := f) fun t ht => (hs t ht).tsum_eq
      simpa only [iteratedDeriv_zero] using h2
    | succ q ih =>
      have h1 := ih.deriv (Eventually.of_forall fun K =>
        (Differentiable.fun_sum fun n _ => cd n q).differentiableOn) Metric.isOpen_ball
      rw [iteratedDeriv_succ]
      refine h1.congr fun K t _ => ?_
      simp only [Function.comp_apply]
      rw [deriv_fun_sum fun n _ => (cd n q) t]
      exact sum_congr rfl fun n _ => by rw [iteratedDeriv_succ]
  have h1 := (key q).tendsto_at h0
  refine tendsto_nhds_unique h1 (tendsto_atTop_of_eventually_const (i₀ := M) fun K hK => ?_)
  refine (sum_subset (range_mono hK) fun n _ hn => ?_).symm
  exact hv n (by simpa using hn)

/-- The `q`-th derivative at `0` of a monomial. -/
lemma iteratedDeriv_mono (c : ℂ) (K q : ℕ) :
    iteratedDeriv q (fun t : ℂ => c * t ^ K) 0 = if K = q then c * q.factorial else 0 := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  split_ifs with h
  · subst h
    rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  · rcases lt_or_gt_of_ne h with h | h
    · rw [Nat.descFactorial_of_lt h, Nat.cast_zero, zero_mul, mul_zero]
    · rw [zero_pow (by omega), mul_zero, mul_zero]

end

end BoundedDegree.Local.Core.Coef
