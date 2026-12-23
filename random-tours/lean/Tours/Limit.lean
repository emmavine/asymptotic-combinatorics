module

public import Tours.LpTools

/-!
# Theorem 1 for bounded costs
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace Tours

variable {s : ℝ} {ρ μ : Measure ℝ}

/-! ## The rescaled costs -/

lemma mp_rsc (hρ : IsCostLaw s ρ) (n d : ℕ) :
    MeasurePreserving (fun (z : Sym2 (Fin n) → ℝ) e => (d:ℝ) ^ (1/s) * z e) (costs n ρ)
      (Measure.pi fun _ => rsc s ρ d) := by
  have := hρ.prob
  have := isProb_rsc hρ d
  exact measurePreserving_pi _ _ fun _ => ⟨measurable_scale s d, rfl⟩

lemma mp_primW (hρ : IsCostLaw s ρ) (n : ℕ) :
    MeasurePreserving (primW (n := n) s ρ) (Measure.pi fun _ => expMeasure 1)
      (Measure.pi fun _ => rsc s ρ (n-1)) := by
  have := hρ.prob
  exact (mp_rsc hρ n (n-1)).comp (mp_gF hρ)

lemma costs_ae_nonneg (hρ : IsCostLaw s ρ) (n : ℕ) : ∀ᵐ z ∂costs n ρ, ∀ e, 0 ≤ z e := by
  have := hρ.prob
  exact ae_all_iff.2 fun e =>
    (measurePreserving_eval (fun _ : Sym2 (Fin n) => ρ) e).quasiMeasurePreserving.ae
      hρ.ae_nonneg

instance (n : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (costs n ρ) := by
  unfold costs; infer_instance

lemma tendsto_exp_neg_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-c * n))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.exp (-c * n)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hc)
  have := ENNReal.tendsto_ofReal h
  rwa [ENNReal.ofReal_zero] at this

/-- The optimal gain on the complete graph does not exceed, nor fall short of, its limit. -/
lemma gain_conc (hs : 0 < s) (hρ : IsCostLaw s ρ) {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Sym2 (Fin n) => rsc s ρ (n-1))
      {W | (gLim 2 s L + η) * n ≤ Gmax (⊤ : SimpleGraph (Fin n)) 2 L W}) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Sym2 (Fin n) => rsc s ρ (n-1))
      {W | Gmax (⊤ : SimpleGraph (Fin n)) 2 L W ≤ (gLim 2 s L - η) * n}) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := Gmax_conc (r := 2) (by norm_num) hs hL hρ hη
  have h2 : ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Sym2 (Fin n) => rsc s ρ (n-1))
        {W | (gLim 2 s L + η) * n ≤ Gmax (⊤ : SimpleGraph (Fin n)) 2 L W}
        ≤ ENNReal.ofReal (Real.exp (-c * n)) ∧
      (Measure.pi fun _ : Sym2 (Fin n) => rsc s ρ (n-1))
        {W | Gmax (⊤ : SimpleGraph (Fin n)) 2 L W ≤ (gLim 2 s L - η) * n}
        ≤ ENNReal.ofReal (Real.exp (-c * n)) := by
    filter_upwards [(tendsto_sub_atTop_nat 2).eventually h, eventually_ge_atTop 2] with n hn h2n
    have e1 : n - 2 + 1 = n - 1 := by omega
    have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 2 + 1) := by
      intro v
      rw [e1, SimpleGraph.IsRegularOfDegree.top v, Fintype.card_fin]
    have h3 := hn n ⊤ hreg
    rw [e1] at h3
    have := isProb_rsc hρ (n-1)
    constructor
    · rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal h3.1
    · rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal h3.2
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_exp_neg_nat hc)
      (Eventually.of_forall fun _ => zero_le) (h2.mono fun _ h => h.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_exp_neg_nat hc)
      (Eventually.of_forall fun _ => zero_le) (h2.mono fun _ h => h.2)⟩

/-! ## The lower bound, for `2`-factors -/

lemma rpow_sub_one_eq {n : ℕ} (hn : 0 < n) (a : ℝ) : (n:ℝ) ^ (a - 1) = (n:ℝ) ^ a / n :=
  Real.rpow_sub_one (by exact_mod_cast hn.ne') a

theorem lower_factor (hs : 0 < s) (hρ : IsCostLaw s ρ) (hμ : IsSolution 2 s μ) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun n : ℕ => costs n ρ
      {z | (n:ℝ) ^ (1/s - 1) * factorCost z < beta s μ - ε}) atTop (𝓝 0) := by
  have := hρ.prob
  have hβ := beta_pos (r := 2) (by norm_num) hs hμ
  have h1 := tendsto_gLim (r := 2) (by norm_num) hs hμ
  obtain ⟨L, hL1, hL⟩ := ((h1.eventually (lt_mem_nhds
    (show beta s μ - ε/2 < beta s μ by linarith))).and (eventually_gt_atTop 0)).exists
  push_cast at hL1
  have h2 := (gain_conc hs hρ hL (half_pos hε)).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  set d : ℝ := ((n-1 : ℕ):ℝ) ^ (1/s) with hd
  have hd0 : 0 ≤ d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmp := mp_rsc hρ n (n-1)
  refine le_trans ?_ (hmp.map_eq ▸ Measure.le_map_apply hmp.measurable.aemeasurable _)
  refine measure_mono_ae ?_
  filter_upwards [costs_ae_nonneg hρ n] with z hz hlt
  change (n:ℝ) ^ (1/s - 1) * factorCost z < beta s μ - ε at hlt
  change (gLim 2 s L + ε/2) * n ≤ Gmax (⊤ : SimpleGraph (Fin n)) 2 L (fun e => d * z e)
  obtain ⟨M, hM, he⟩ := exists_leastCost (Pr := IsTwoFactor)
    ((exists_tour hn).imp fun M h => h.isTwoFactor) z
  have hp : M ∈ pfac (⊤ : SimpleGraph (Fin n)) 2 := by
    refine mem_pfac.2 ⟨fun e h => ?_, fun v => (hM.2 v).le⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_top]; exact hM.1 e h
  have h3 : ∑ e ∈ M, gainφ L (d * z e) ≤ Gmax (⊤ : SimpleGraph (Fin n)) 2 L (fun e => d * z e) :=
    le_sup' (fun M => ∑ e ∈ M, gainφ L (d * z e)) hp
  have h4 : ∑ e ∈ M, gainφ L (d * z e) = 2 * L * n - d * factorCost z := by
    unfold factorCost
    rw [he, mul_sum]
    unfold gainφ
    rw [sum_sub_distrib, sum_const, hM.card, nsmul_eq_mul]
    congr 1
    · ring
    · exact sum_congr rfl fun e _ => max_eq_left (mul_nonneg hd0 (hz e))
  have hf0 : 0 ≤ factorCost z := leastCost_nonneg hz
  have h5 : d * factorCost z / n ≤ (n:ℝ) ^ (1/s - 1) * factorCost z := by
    rw [rpow_sub_one_eq hn0, div_mul_eq_mul_div]
    gcongr
    rw [hd]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) (by positivity)
  have h6 : d * factorCost z < (beta s μ - ε) * n := by
    have := lt_of_le_of_lt h5 hlt
    rwa [div_lt_iff₀ hn'] at this
  have h7 : (gLim 2 s L + ε/2) * n ≤ (2 * L - (beta s μ - ε)) * n :=
    mul_le_mul_of_nonneg_right (by linarith) hn'.le
  linarith [sub_mul (2*L) (beta s μ - ε) (n:ℝ)]

/-! ## Short cycles -/

lemma measurable_cyc (t : ℝ) (n j : ℕ) :
    Measurable fun W : Sym2 (Fin n) → ℝ => (#(cycSet (openE t W) j) : ℝ) := by
  have h : (fun W : Sym2 (Fin n) → ℝ => (#(cycSet (openE t W) j) : ℝ))
      = fun W => ∑ f : Fin (j+3) → Fin n,
          if Function.Injective f ∧ ∀ i, W s(f i, f (i+1)) ≤ t then (1:ℝ) else 0 := by
    funext W
    have : cycSet (openE t W) j
        = univ.filter fun f => Function.Injective f ∧ ∀ i, W s(f i, f (i+1)) ≤ t := by
      ext f; simp [cycSet, openE]
    rw [this, card_filter]; push_cast; rfl
  rw [h]
  refine Finset.measurable_sum _ fun f _ => Measurable.ite ?_ measurable_const measurable_const
  have h2 : MeasurableSet {W : Sym2 (Fin n) → ℝ | ∀ i, W s(f i, f (i+1)) ≤ t} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  by_cases hf : Function.Injective f
  · simpa [hf] using h2
  · simp [hf]

/-- Few short cycles of cheap edges. -/
lemma few_cycles (hs : 0 < s) (hρ : IsCostLaw s ρ) {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (j₀ : ℕ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Sym2 (Fin n) => rsc s ρ (n-1))
      {W | a * n < ∑ j ∈ range j₀, (#(cycSet (openE t W) j) : ℝ)}) atTop (𝓝 0) := by
  have := hρ.prob
  set B : ℝ := 4 * t ^ s with hB
  set S : ℝ := ∑ j ∈ range j₀, B ^ (j+3) with hS
  -- the probability of a cheap edge
  have hF : ∀ᶠ n : ℕ in atTop, (n:ℝ) * (rsc s ρ (n-1)).real (Set.Iic t) ≤ B := by
    have h1 : Tendsto (fun n : ℕ => t / ((n-1 : ℕ):ℝ) ^ (1/s)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by positivity)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)))
      · filter_upwards [eventually_gt_atTop 1] with n hn
        have : (0:ℝ) < ((n-1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        exact div_pos ht (Real.rpow_pos_of_pos this _)
    have h2 := (hρ.zero.comp h1).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
    filter_upwards [h2, eventually_ge_atTop 2] with n hn h2n
    have hd : (0:ℝ) < ((n-1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hds : 0 < ((n-1 : ℕ):ℝ) ^ (1/s) := Real.rpow_pos_of_pos hd _
    have e1 : (rsc s ρ (n-1)).real (Set.Iic t)
        = ρ.real (Set.Iic (t / ((n-1 : ℕ):ℝ) ^ (1/s))) := by
      unfold rsc
      rw [map_measureReal_apply (measurable_scale s (n-1)) measurableSet_Iic]
      congr 1; ext z
      simp only [Set.mem_preimage, Set.mem_Iic]
      rw [le_div_iff₀ hds, mul_comm]
    have e2 : (t / ((n-1 : ℕ):ℝ) ^ (1/s)) ^ s = t ^ s / ((n-1 : ℕ):ℝ) := by
      rw [Real.div_rpow ht.le hds.le, ← Real.rpow_mul hd.le, one_div_mul_cancel hs.ne',
        Real.rpow_one]
    simp only [Function.comp] at hn
    rw [e2, div_lt_iff₀ (div_pos (Real.rpow_pos_of_pos ht _) hd)] at hn
    rw [e1]
    have hn2 : (n:ℝ) ≤ 2 * ((n-1 : ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n-1))
    have hts : 0 ≤ t ^ s := Real.rpow_nonneg ht.le _
    calc (n:ℝ) * ρ.real (Set.Iic (t / ((n-1 : ℕ):ℝ) ^ (1/s)))
        ≤ (2 * ((n-1 : ℕ):ℝ)) * (2 * (t ^ s / ((n-1 : ℕ):ℝ))) :=
          mul_le_mul hn2 hn.le measureReal_nonneg (by positivity)
      _ = B := by rw [hB]; field_simp; ring
  have hbound : ∀ᶠ n : ℕ in atTop, (Measure.pi fun _ : Sym2 (Fin n) => rsc s ρ (n-1))
      {W | a * n < ∑ j ∈ range j₀, (#(cycSet (openE t W) j) : ℝ)}
      ≤ ENNReal.ofReal (S / a / n) := by
    filter_upwards [hF, eventually_gt_atTop 0] with n hn hn0
    have := isProb_rsc hρ (n-1)
    have hn' : (0:ℝ) < n := by exact_mod_cast hn0
    set P : Measure (Sym2 (Fin n) → ℝ) := Measure.pi fun _ => rsc s ρ (n-1) with hP
    have hPp : IsProbabilityMeasure P := by rw [hP]; infer_instance
    have hint : ∀ j, Integrable (fun W => (#(cycSet (openE t W) j) : ℝ)) P := fun j => by
      refine Integrable.of_bound (measurable_cyc t n j).aestronglyMeasurable
        (Fintype.card (Fin (j+3) → Fin n)) (ae_of_all _ fun W => ?_)
      rw [Real.norm_natCast]
      exact_mod_cast card_le_univ _
    have hmean : ∫ W, ∑ j ∈ range j₀, (#(cycSet (openE t W) j) : ℝ) ∂P ≤ S := by
      rw [integral_finsetSum _ fun j _ => hint j]
      refine sum_le_sum fun j _ => ?_
      refine (cyc_mean _ t j).trans ?_
      exact pow_le_pow_left₀ (mul_nonneg hn'.le measureReal_nonneg) hn _
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun W => ∑ j ∈ range j₀, (#(cycSet (openE t W) j) : ℝ))
      (ae_of_all _ fun W => sum_nonneg fun j _ => Nat.cast_nonneg _)
      (integrable_finsetSum _ fun j _ => hint j) (a * n)
    have h3 : P.real {W | a * n ≤ ∑ j ∈ range j₀, (#(cycSet (openE t W) j) : ℝ)} ≤ S / a / n := by
      rw [div_div, le_div_iff₀ (by positivity), mul_comm]
      exact hmk.trans hmean
    refine le_trans (measure_mono
      (t := {W | a * n ≤ ∑ j ∈ range j₀, (#(cycSet (openE t W) j) : ℝ)}) fun W h => ?_)
      (le_of_eq_of_le (ofReal_measureReal (μ := P)).symm (ENNReal.ofReal_le_ofReal h3))
    exact le_of_lt (α := ℝ) h
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (S / a / n)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (S / a))
    rwa [ENNReal.ofReal_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) hbound

/-! ## The upper bound -/

lemma tendsto_ratio (s : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ) / ((n-1 : ℕ):ℝ)) ^ (1/s)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) / ((n-1 : ℕ):ℝ)) atTop (𝓝 1) := by
    refine (tendsto_natCast_div_add_atTop (-1 : ℝ)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Nat.cast_sub hn]; push_cast; rw [sub_eq_add_neg]
  have := h1.rpow_const (p := 1/s) (Or.inl one_ne_zero)
  rwa [Real.one_rpow] at this

/-- The rescaling with `n` and with `n - 1`. -/
lemma rescale {n : ℕ} (hn : 2 ≤ n) (s T : ℝ) :
    (n:ℝ) ^ (1/s - 1) * T
      = ((n:ℝ) / ((n-1 : ℕ):ℝ)) ^ (1/s) * ((((n-1 : ℕ):ℝ) ^ (1/s) * T) / n) := by
  have hd : (0:ℝ) < ((n-1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hds : ((n-1 : ℕ):ℝ) ^ (1/s) ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
  rw [rpow_sub_one_eq (by omega), Real.div_rpow (Nat.cast_nonneg _) hd.le]
  field_simp

lemma delta_log {δ : ℝ} (hδ : 0 < δ) : δ * Real.log (1 + 1/δ) ≤ 2 * Real.sqrt δ := by
  have h1 : Real.log (1 + 1/δ) ≤ 2 * Real.sqrt (1/δ) := by
    have h2 : 0 < 1 + 1/δ := by positivity
    have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h2)
    rw [Real.log_sqrt h2.le] at h3
    have h4 : Real.sqrt (1 + 1/δ) ≤ 1 + Real.sqrt (1/δ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have := Real.sq_sqrt (show 0 ≤ 1/δ by positivity)
      nlinarith [Real.sqrt_nonneg (1/δ)]
    linarith
  have h5 : δ * Real.sqrt (1/δ) = Real.sqrt δ := by
    rw [one_div, Real.sqrt_inv, ← div_eq_mul_inv, Real.div_sqrt]
  calc _ ≤ δ * (2 * Real.sqrt (1/δ)) := by gcongr
    _ = _ := by rw [← h5]; ring

theorem upper_tour (hs : 0 < s) (hρ : IsCostLaw s ρ) {Z : ℝ} (hZ : ρ (Set.Ioi Z) = 0)
    (hμ : IsSolution 2 s μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => costs n ρ
      {z | beta s μ + ε < (n:ℝ) ^ (1/s - 1) * tourCost z}) atTop (𝓝 0) := by
  have := hρ.prob
  have hβ := beta_pos (r := 2) (by norm_num) hs hμ
  set β := beta s μ with hβd
  set η : ℝ := min (ε/16) 1 with hη
  have hη0 : 0 < η := lt_min (by positivity) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε/16 := min_le_left _ _
  set c : ℝ := 1 + ε / (8 * (β + 2)) with hc
  have hc1 : 1 < c := by rw [hc]; have : 0 < ε / (8 * (β + 2)) := by positivity
                         linarith
  have hc0 : 0 < c := one_pos.trans hc1
  have htot : c * (β + 2*η) + 2*η ≤ β + ε/2 := by
    have h1 : ε / (8 * (β + 2)) * (β + 2*η) ≤ ε/8 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    rw [hc]; nlinarith
  obtain ⟨θ, hθ1, hθ0, hθc⟩ : ∃ θ : ℝ, θ < 1 ∧ 0 < θ ∧ (1 / (1 - θ)) ^ (1/s) < c := by
    have h1 : Tendsto (fun θ : ℝ => (1 / (1 - θ)) ^ (1/s)) (𝓝 0) (𝓝 1) := by
      have h2 : Tendsto (fun θ : ℝ => 1 / (1 - θ)) (𝓝 0) (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1:ℝ))).div
          ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_id (x := 𝓝 (0:ℝ)))) (by norm_num)
        simpa [Pi.div_def] using this
      have := h2.rpow_const (p := 1/s) (Or.inl one_ne_zero)
      rwa [Real.one_rpow] at this
    have h3 := ((h1.eventually (gt_mem_nhds hc1)).and (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
    obtain ⟨θ, ⟨h4, h5⟩, h6⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
    exact ⟨θ, h5, h6, h4⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 10400 ≤ K := ⟨_, le_rfl⟩
  set k := 5 + 2*K with hk
  have hk0 : 0 < k := by omega
  obtain ⟨A, hA, cl, hcl, hb⟩ := bundle hs hρ hZ hθ0 hθ1 hθc (K := K) hK
  obtain ⟨CR, hCR, hR⟩ := R_moments hs hA.le k (q := 1) le_rfl
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨τ, hτ, hτe⟩ : ∃ τ : ℝ, 0 < τ ∧ ENNReal.ofReal τ ≤ e / 2 := by
    have h2 : e / 2 ≠ 0 := (ENNReal.half_pos he.ne').ne'
    by_cases h : e / 2 = ⊤
    · exact ⟨1, one_pos, by rw [h]; exact le_top⟩
    · exact ⟨(e/2).toReal, ENNReal.toReal_pos h2 h, (ENNReal.ofReal_toReal h).le⟩
  set T : ℝ := CR / τ + 1 with hT
  have hT0 : 0 < T := by positivity
  have hCRT : CR / T ≤ τ := by
    rw [div_le_iff₀ hT0, hT]
    have : τ * (CR / τ + 1) = CR + τ := by field_simp
    linarith
  -- the proportion of paths
  set D : ℝ := 24 * k * T + 1 with hD
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hD0 : 0 < D := by positivity
  set δ : ℝ := (η ^ 2 / D) ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hcoef : 2 * k * (6 * δ * Real.log (1 + 1/δ)) * T ≤ η ^ 2 := by
    have h1 := delta_log hδ0
    have h2 : Real.sqrt δ = η ^ 2 / D := by
      rw [hδ, Real.sqrt_sq (by positivity)]
    rw [h2] at h1
    calc _ = 12 * k * T * (δ * Real.log (1 + 1/δ)) := by ring
      _ ≤ 12 * k * T * (2 * (η ^ 2 / D)) := by gcongr
      _ = (24 * k * T) * (η ^ 2 / D) := by ring
      _ ≤ D * (η ^ 2 / D) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hD]; linarith
      _ = _ := by field_simp
  -- the penalty
  obtain ⟨L, hL1, hL2, hL3⟩ : ∃ L : ℝ, L * 2 - gLim 2 s L < β + η ∧ (β + 2*η) / δ < L ∧ 0 < L := by
    have h1 := tendsto_gLim (r := 2) (by norm_num) hs hμ
    have h2 := h1.eventually (gt_mem_nhds (show beta s μ < β + η by rw [← hβd]; linarith))
    obtain ⟨L, h3, h4, h5⟩ := (h2.and ((eventually_gt_atTop ((β + 2*η) / δ)).and
      (eventually_gt_atTop 0))).exists
    exact ⟨L, by exact_mod_cast h3, h4, h5⟩
  obtain ⟨j₀, hj₀, hj₀δ⟩ : ∃ j₀ : ℕ, 0 < j₀ ∧ (1:ℝ) / j₀ ≤ δ/4 := by
    obtain ⟨j, hj⟩ := exists_nat_gt (4 / δ)
    have hj0 : (0:ℝ) < j := lt_trans (by positivity) hj
    refine ⟨j, by exact_mod_cast hj0, ?_⟩
    rw [div_lt_iff₀ hδ0] at hj
    rw [div_le_iff₀ hj0]; linarith
  have hG := (gain_conc hs hρ hL3 hη0).2
  have hC := few_cycles hs hρ (t := 2*L) (a := δ/4) (by positivity) (by positivity) j₀
  have h8 : Tendsto (fun n : ℕ => ENNReal.ofReal (8 * (1 / (n:ℝ)) ^ K)) atTop (𝓝 0) := by
    have h1 := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow K).const_mul 8
    rw [zero_pow (by omega), mul_zero] at h1
    have := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at this
  have hsum := (h8.add hG).add hC
  rw [add_zero, add_zero] at hsum
  have hratio : ∀ᶠ n : ℕ in atTop,
      ((n:ℝ) / ((n-1 : ℕ):ℝ)) ^ (1/s) * (β + ε/2) < β + ε := by
    have h1 := (tendsto_ratio s).mul_const (β + ε/2)
    rw [one_mul] at h1
    exact h1.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hb L hL3, hratio, hcl.eventually (gt_mem_nhds hη0),
    (ENNReal.tendsto_nhds_zero.1 hsum) (e/2) (ENNReal.half_pos he.ne'), eventually_ge_atTop 3]
    with n ⟨hm, 𝒢, h𝒢, hgood⟩ hr hcln hsm hn
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hmp := mp_zOf (n := n) (k := k) (m := mN K n) hρ hθ0 hθ1 hk0 hm
  have hSm : MeasurableSet {z : Sym2 (Fin n) → ℝ | β + ε < (n:ℝ) ^ (1/s - 1) * tourCost z} :=
    measurableSet_lt measurable_const (measurable_leastCost.const_mul _)
  rw [← hmp.measure_preimage hSm.nullMeasurableSet]
  set E2 : Set (Sym2 (Fin n) → ℝ) :=
    {W | Gmax (⊤ : SimpleGraph (Fin n)) 2 L W ≤ (gLim 2 s L - η) * n} with hE2
  set E3 : Set (Sym2 (Fin n) → ℝ) :=
    {W | δ/4 * n < ∑ j ∈ range j₀, (#(cycSet (openE (2*L) W) j) : ℝ)} with hE3
  set E4 : Set (Fin k × Fin n × Fin n → ℝ) := {y | T * n < R2 s A (n-1) y} with hE4
  set P := smpLaw n k (mN K n) with hP
  have hsub : zOf ρ θ ⁻¹' {z : Sym2 (Fin n) → ℝ | β + ε < (n:ℝ) ^ (1/s - 1) * tourCost z}
      ⊆ ((𝒢ᶜ ∪ {x : Smp n k (mN K n) | primW s ρ x.1 ∈ E2})
          ∪ {x : Smp n k (mN K n) | primW s ρ x.1 ∈ E3})
          ∪ {x : Smp n k (mN K n) | x.2.1 ∈ E4} := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_setOf_eq] at hcon
    obtain ⟨⟨⟨hxG, h2⟩, h3⟩, h4⟩ := hcon
    change β + ε < (n:ℝ) ^ (1/s - 1) * tourCost (zOf ρ θ x) at hx
    rw [rescale (by omega)] at hx
    set W := primW s ρ x.1 with hW
    set M := Mopt L W with hM
    obtain ⟨N, e1, e2, e3⟩ := hgood x hxG
    rw [← hW, ← hM] at e1 e3
    have hW0 : ∀ e, 0 ≤ W e := fun e =>
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (gF_nonneg _)
    replace h2 : (gLim 2 s L - η) * n < Gmax (⊤ : SimpleGraph (Fin n)) 2 L W := not_le.1 h2
    replace h3 : ∑ j ∈ range j₀, (#(cycSet (openE (2*L) W) j) : ℝ) ≤ δ/4 * n := not_lt.1 h3
    replace h4 : R2 s A (n-1) x.2.1 ≤ T * n := not_lt.1 h4
    have hgain : ∑ e ∈ M, (2 * L - W e) = Gmax (⊤ : SimpleGraph (Fin n)) 2 L W := by
      rw [← Mopt_gain L W, ← hM]
      exact sum_congr rfl fun e _ => by unfold gainφ; rw [max_eq_left (hW0 e)]
    have hsumW : ∑ e ∈ M, W e = 2 * L * #M - Gmax (⊤ : SimpleGraph (Fin n)) 2 L W := by
      rw [← hgain, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
    have hgainle : Gmax (⊤ : SimpleGraph (Fin n)) 2 L W ≤ 2 * L * #M := by
      have h1 : 0 ≤ ∑ e ∈ M, W e := sum_nonneg fun e _ => hW0 e
      linarith
    obtain ⟨hpath, hlen, -⟩ := pdat_spec (Mopt_pfac L W)
    rw [← hM] at hpath hlen
    have hfle := List.length_filter_le (fun c => by classical exact decide (IsClosed M c))
      (pdat M).1
    have hMn : #M ≤ n := by
      classical
      have := List.length_filter_le (fun c => decide (IsClosed M c)) (pdat M).1
      omega
    have hsumle : ∑ e ∈ M, W e ≤ (β + 2*η) * n := by
      have h5 : 2 * L * (#M:ℝ) ≤ 2 * L * n := by
        have : (#M:ℝ) ≤ n := by exact_mod_cast hMn
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h6 : (2 * L - gLim 2 s L + η) * n ≤ (β + 2*η) * n :=
        mul_le_mul_of_nonneg_right (by linarith) hn'.le
      have h7 : (2 * L - gLim 2 s L + η) * n = 2 * L * n - (gLim 2 s L - η) * n := by ring
      linarith
    -- few paths
    have hpaths : ((pdat M).1.length : ℝ) ≤ δ * n := by
      classical
      have h5 : (n:ℝ) - #M ≤ δ/2 * n := by
        have h6 : 2 * L * ((n:ℝ) - #M) ≤ (β + 2*η) * n := by
          have : 2 * L * ((n:ℝ) - #M) = 2 * L * n - 2 * L * #M := by ring
          have h7 : (gLim 2 s L - η) * n ≥ (2*L - (β + 2*η)) * n :=
            mul_le_mul_of_nonneg_right (by linarith) hn'.le
          linarith [sub_mul (2*L) (β + 2*η) (n:ℝ)]
        have h8 : β + 2*η ≤ δ * L := by
          rw [div_lt_iff₀ hδ0] at hL2; linarith
        have h9 : (β + 2*η) * n ≤ δ * L * n := mul_le_mul_of_nonneg_right h8 hn'.le
        have h10 : 2 * L * ((n:ℝ) - #M) ≤ 2 * L * (δ/2 * n) := by
          refine h6.trans (h9.trans_eq ?_); ring
        exact le_of_mul_le_mul_left h10 (by positivity)
      have hO : M ⊆ openE (2*L) W := fun e he =>
        mem_filter.2 ⟨mem_univ _, Mopt_open L W hW0 e he⟩
      have h11 := closed_count hO hpath hj₀
      have h12 : (n:ℝ) / j₀ ≤ δ/4 * n := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right hj₀δ hn'.le
      have h13 : ((pdat M).1.length : ℝ)
          ≤ (n - #M) + (((pdat M).1.filter fun c => IsClosed M c).length : ℝ) := by
        have h14 : #M + (pdat M).1.length
            ≤ n + ((pdat M).1.filter fun c => IsClosed M c).length := by convert hlen
        have h15 : (#M:ℝ) + (pdat M).1.length
            ≤ n + (((pdat M).1.filter fun c => IsClosed M c).length : ℝ) := by exact_mod_cast h14
        linarith
      linarith
    have hN : N ≤ η * n := by
      refine (e3 δ hδ0 hpaths).trans ?_
      have h5 : 0 ≤ Real.log (1 + 1/δ) := Real.log_nonneg (by
        have : 0 < 1/δ := by positivity
        linarith)
      have h6 : 0 ≤ (2:ℝ) * k * (6 * (δ * n) * Real.log (1 + 1 / δ)) := by positivity
      have h7 : 2 * (5 + 2*K : ℕ) * (6 * (δ * n) * Real.log (1 + 1 / δ))
          = 2 * (k:ℝ) * (6 * (δ * n) * Real.log (1 + 1 / δ)) := by rw [hk]
      rw [h7, ← Real.sqrt_mul h6, Real.sqrt_le_left (by positivity)]
      calc _ ≤ 2 * (k:ℝ) * (6 * (δ * n) * Real.log (1 + 1 / δ)) * (T * n) :=
            mul_le_mul_of_nonneg_left h4 h6
        _ = (2 * k * (6 * δ * Real.log (1 + 1 / δ)) * T) * (n:ℝ)^2 := by ring
        _ ≤ η^2 * (n:ℝ)^2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = _ := by ring
    have htotal : ((n-1 : ℕ):ℝ) ^ (1/s) * tourCost (zOf ρ θ x) ≤ (β + ε/2) * n := by
      refine e1.trans ?_
      have h5 : c * ∑ e ∈ M, W e ≤ c * ((β + 2*η) * n) :=
        mul_le_mul_of_nonneg_left hsumle hc0.le
      have h6 : cl n ≤ η * n := by
        rw [div_lt_iff₀ hn'] at hcln; exact hcln.le
      have h7 : (c * (β + 2*η) + 2*η) * n ≤ (β + ε/2) * n :=
        mul_le_mul_of_nonneg_right htot hn'.le
      have h8 : (c * (β + 2*η) + 2*η) * n = c * ((β + 2*η) * n) + η * n + η * n := by ring
      linarith
    have h9 : ((n-1 : ℕ):ℝ) ^ (1/s) * tourCost (zOf ρ θ x) / n ≤ β + ε/2 := by
      rw [div_le_iff₀ hn']; exact htotal
    have h10 := mul_le_mul_of_nonneg_left h9
      (show 0 ≤ ((n:ℝ) / ((n-1 : ℕ):ℝ)) ^ (1/s) by positivity)
    linarith
  -- the probabilities
  have q1 : P 𝒢ᶜ ≤ ENNReal.ofReal (8 * (1 / (n:ℝ)) ^ K) := by
    rw [← ofReal_measureReal (μ := P)]
    exact ENNReal.ofReal_le_ofReal h𝒢
  have hfst : MeasurePreserving (fun x : Smp n k (mN K n) => primW s ρ x.1) P
      (Measure.pi fun _ => rsc s ρ (n-1)) := by
    have := isProb_rsc hρ (n-1)
    exact (mp_primW hρ n).comp measurePreserving_fst
  have q2 : P {x | primW s ρ x.1 ∈ E2} ≤ (Measure.pi fun _ => rsc s ρ (n-1)) E2 :=
    le_of_le_of_eq (Measure.le_map_apply hfst.measurable.aemeasurable E2) (by rw [hfst.map_eq])
  have q3 : P {x | primW s ρ x.1 ∈ E3} ≤ (Measure.pi fun _ => rsc s ρ (n-1)) E3 :=
    le_of_le_of_eq (Measure.le_map_apply hfst.measurable.aemeasurable E3) (by rw [hfst.map_eq])
  have q4 : P {x | x.2.1 ∈ E4} ≤ ENNReal.ofReal τ := by
    have hsnd : MeasurePreserving (fun x : Smp n k (mN K n) => x.2.1) P
        (Measure.pi fun _ => expMeasure 1) := measurePreserving_fst.comp measurePreserving_snd
    refine le_trans (le_of_le_of_eq (Measure.le_map_apply hsnd.measurable.aemeasurable E4)
      (by rw [hsnd.map_eq])) ?_
    set Q : Measure (Fin k × Fin n × Fin n → ℝ) := Measure.pi fun _ => expMeasure 1 with hQ
    have hQp : IsProbabilityMeasure Q := by rw [hQ]; infer_instance
    obtain ⟨r1, r2, -, -⟩ := hR n hn0
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := Q) (f := fun y => R2 s A (n-1) y)
      (ae_of_all _ fun y => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        add_nonneg (sq_nonneg _) (sq_nonneg _)) r1 (T * n)
    have h3 : Q.real {y | T * n ≤ R2 s A (n-1) y} ≤ τ := by
      refine le_trans ?_ hCRT
      rw [le_div_iff₀ hT0]
      have h4 := hmk.trans r2
      have h5 : (Q.real {y | T * n ≤ R2 s A (n-1) y} * T) * n ≤ CR * n := by
        refine le_of_eq_of_le ?_ h4; ring
      exact le_of_mul_le_mul_right h5 hn'
    refine le_trans (measure_mono (t := {y | T * n ≤ R2 s A (n-1) y}) fun y h => ?_)
      (le_of_eq_of_le (ofReal_measureReal (μ := Q)).symm (ENNReal.ofReal_le_ofReal h3))
    exact le_of_lt (α := ℝ) h
  calc P _ ≤ P (((𝒢ᶜ ∪ {x | primW s ρ x.1 ∈ E2}) ∪ {x | primW s ρ x.1 ∈ E3})
          ∪ {x | x.2.1 ∈ E4}) := measure_mono hsub
    _ ≤ P 𝒢ᶜ + P {x | primW s ρ x.1 ∈ E2} + P {x | primW s ρ x.1 ∈ E3}
          + P {x | x.2.1 ∈ E4} := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ (ENNReal.ofReal (8 * (1 / (n:ℝ)) ^ K) + (Measure.pi fun _ => rsc s ρ (n-1)) E2
          + (Measure.pi fun _ => rsc s ρ (n-1)) E3) + ENNReal.ofReal τ :=
        add_le_add (add_le_add (add_le_add q1 q2) q3) q4
    _ ≤ e/2 + e/2 := add_le_add hsm hτe
    _ = e := ENNReal.add_halves e

/-! ## The moments -/

theorem moment_tour (hs : 0 < s) (hρ : IsCostLaw s ρ) {Z : ℝ} (hZ : ρ (Set.Ioi Z) = 0)
    {q : ℝ} (hq : 1 ≤ q) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun z => (n:ℝ) ^ (1/s - 1) * tourCost z) (ENNReal.ofReal q) (costs n ρ) ≤ C := by
  have := hρ.prob
  have hq0 : 0 < q := by linarith
  obtain ⟨θ, hθ0, hθ1⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 := ⟨1/2, by norm_num, by norm_num⟩
  set c : ℝ := (1 / (1 - θ)) ^ (1/s) + 1 with hc
  have hθc : (1 / (1 - θ)) ^ (1/s) < c := by rw [hc]; linarith
  have hc0 : 0 < c := by
    have : 0 ≤ (1 / (1 - θ)) ^ (1/s) := Real.rpow_nonneg (by
      have : 0 < 1 - θ := by linarith
      positivity) _
    linarith
  set K : ℕ := max 10400 ⌈q * (1/s + 1)⌉₊ with hK
  have hKq : q * (1/s + 1) ≤ K :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  set k := 5 + 2*K with hk
  have hk0 : 0 < k := by omega
  obtain ⟨A, hA, cl, hcl, hb⟩ := bundle hs hρ hZ hθ0 hθ1 hθc (K := K) (le_max_left _ _)
  obtain ⟨CR, hCR, hR⟩ := R_moments hs hA.le k (q := q) hq
  set Z' : ℝ := max Z 0 with hZ'
  have hZ0 : 0 ≤ Z' := le_max_right _ _
  obtain ⟨hgZ, -⟩ := gF_bound hs hρ hZ
  set a : ℝ := (2:ℝ) ^ (1/s) with ha
  have ha0 : 0 ≤ a := by positivity
  set C1 : ℝ≥0∞ := ENNReal.ofReal (a * (c * 2 + 1)) with hC1
  set C2 : ℝ≥0∞ := ENNReal.ofReal (a * CR ^ (1/q)) with hC2
  set C3 : ℝ≥0∞ := ENNReal.ofReal (Z' * 8 ^ (1/q)) with hC3
  refine ⟨C1 + C2 + C3, by simp [hC1, hC2, hC3], ?_⟩
  filter_upwards [hb 1 one_pos, hcl.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 3]
    with n ⟨hm, 𝒢, h𝒢, hgood⟩ hcln hn
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hmp := mp_zOf (n := n) (k := k) (m := mN K n) hρ hθ0 hθ1 hk0 hm
  set P := smpLaw n k (mN K n) with hP
  have hYm : Measurable fun z : Sym2 (Fin n) → ℝ => (n:ℝ) ^ (1/s - 1) * tourCost z :=
    measurable_leastCost.const_mul _
  rw [← eLpNorm_comp_measurePreserving hYm.aestronglyMeasurable hmp]
  set B : Set (Smp n k (mN K n)) := toMeasurable P 𝒢ᶜ with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  set R : Smp n k (mN K n) → ℝ := fun x => R1 s A (n-1) x.2.1 / n with hRd
  have hsnd : MeasurePreserving (fun x : Smp n k (mN K n) => x.2.1) P
      (Measure.pi fun _ => expMeasure 1) := measurePreserving_fst.comp measurePreserving_snd
  have hR1m : Measurable fun y : Fin k × Fin n × Fin n → ℝ => R1 s A (n-1) y / n := by
    have h1 := fun ℓ u => measurable_rowMin (n := n) (k := k) ℓ u
    have h2 := fun ℓ u => measurable_colMin (n := n) (k := k) ℓ u
    unfold R1 cJ; fun_prop
  have hR10 : ∀ y : Fin k × Fin n × Fin n → ℝ, 0 ≤ R1 s A (n-1) y / n := fun y => by
    refine div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_) hn'.le
    exact add_nonneg (cJ_nonneg hA.le _ _) (cJ_nonneg hA.le _ _)
  set f1 : Smp n k (mN K n) → ℝ := fun _ => a * (c * 2 + 1)
  set f2 : Smp n k (mN K n) → ℝ := fun x => a * R x
  set f3 : Smp n k (mN K n) → ℝ := B.indicator fun _ => (n:ℝ) ^ (1/s + 1) * Z'
  have hf2m : Measurable f2 := (hR1m.comp hsnd.measurable).const_mul a
  have hpt : ∀ x : Smp n k (mN K n),
      ‖((fun z => (n:ℝ) ^ (1/s - 1) * tourCost z) ∘ zOf ρ θ) x‖ ≤ (f1 + f2 + f3) x := by
    intro x
    have hz0 : ∀ e, 0 ≤ zOf ρ θ x e := fun e => gF_nonneg _
    have ht0 : 0 ≤ tourCost (zOf ρ θ x) := leastCost_nonneg hz0
    have hY0 : 0 ≤ (n:ℝ) ^ (1/s - 1) * tourCost (zOf ρ θ x) := by positivity
    simp only [Function.comp, Pi.add_apply]
    rw [Real.norm_of_nonneg hY0]
    have h10 : 0 ≤ f1 x := by
      simp only [f1]; exact mul_nonneg ha0 (by linarith)
    have h20 : 0 ≤ f2 x := mul_nonneg ha0 (hR10 _)
    have h30 : 0 ≤ f3 x := Set.indicator_nonneg (fun _ _ => by positivity) _
    by_cases hx : x ∈ B
    · have h3 : f3 x = (n:ℝ) ^ (1/s + 1) * Z' := by simp only [f3]; exact Set.indicator_of_mem hx _
      have h1 : tourCost (zOf ρ θ x) ≤ (n:ℝ)^2 * Z' := by
        refine (leastCost_le_sum hz0).trans ?_
        refine (sum_le_sum (g := fun _ => Z') fun e _ => hgZ _).trans ?_
        rw [sum_const, nsmul_eq_mul, card_univ]
        refine mul_le_mul_of_nonneg_right ?_ hZ0
        have h2 : Fintype.card (Sym2 (Fin n)) ≤ n^2 := by
          have := Fintype.card_le_of_surjective (fun q : Fin n × Fin n => s(q.1, q.2))
            (fun e => Sym2.ind (fun x y => ⟨(x, y), rfl⟩) e)
          simpa [sq] using this
        exact_mod_cast h2
      have h2 : (n:ℝ) ^ (1/s - 1) * tourCost (zOf ρ θ x) ≤ (n:ℝ) ^ (1/s + 1) * Z' := by
        calc _ ≤ (n:ℝ) ^ (1/s - 1) * ((n:ℝ)^2 * Z') := by gcongr
          _ = _ := by
              rw [← mul_assoc, ← Real.rpow_natCast (n:ℝ) 2, ← Real.rpow_add hn']
              congr 2; push_cast; ring
      linarith
    · have hxG : x ∈ 𝒢 := by
        by_contra h
        exact hx (subset_toMeasurable P _ h)
      obtain ⟨N, e1, e2, -⟩ := hgood x hxG
      set W := primW s ρ x.1 with hW
      set M := Mopt 1 W with hM
      have hW0 : ∀ e, 0 ≤ W e := fun e =>
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (gF_nonneg _)
      have hMn : #M ≤ n := by
        classical
        obtain ⟨-, hlen, -⟩ := pdat_spec (Mopt_pfac 1 W)
        rw [← hM] at hlen
        have := List.length_filter_le (fun c => decide (IsClosed M c)) (pdat M).1
        omega
      have hsumW : ∑ e ∈ M, W e ≤ 2 * n := by
        refine (sum_le_sum (g := fun _ => (2:ℝ)) fun e he => ?_).trans ?_
        · have := Mopt_open 1 W hW0 e he; linarith
        · rw [sum_const, nsmul_eq_mul, mul_comm]
          have : (#M:ℝ) ≤ n := by exact_mod_cast hMn
          linarith
      have h4 : ((n-1 : ℕ):ℝ) ^ (1/s) * tourCost (zOf ρ θ x) / n ≤ (c * 2 + 1) + R x := by
        rw [div_le_iff₀ hn']
        refine e1.trans ?_
        have h5 : c * ∑ e ∈ M, W e ≤ c * (2 * n) := mul_le_mul_of_nonneg_left hsumW hc0.le
        have h6 : cl n ≤ n := by
          rw [div_lt_iff₀ hn', one_mul] at hcln; exact hcln.le
        have h7 : R x * n = R1 s A (n-1) x.2.1 := by
          simp only [hRd]; field_simp
        have h8 : (c * 2 + 1 + R x) * n = c * (2 * n) + R x * n + n := by ring
        linarith
      have h9 : ((n:ℝ) / ((n-1 : ℕ):ℝ)) ^ (1/s) ≤ a := by
        have hd : (0:ℝ) < ((n-1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [div_le_iff₀ hd]
        exact_mod_cast (by omega : n ≤ 2 * (n-1))
      have h11 : (n:ℝ) ^ (1/s - 1) * tourCost (zOf ρ θ x) ≤ a * ((c * 2 + 1) + R x) := by
        rw [rescale (by omega)]
        exact mul_le_mul h9 h4 (div_nonneg (mul_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) ht0) hn'.le) ha0
      have h12 : f1 x + f2 x = a * ((c * 2 + 1) + R x) := by simp only [f1, f2]; ring
      linarith
  have hq1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hqne : ENNReal.ofReal q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  refine (eLpNorm_mono_real (hYm.comp hmp.measurable).aestronglyMeasurable hpt).trans ?_
  refine (eLpNorm_add_le hq1).trans (add_le_add ((eLpNorm_add_le hq1).trans (add_le_add ?_ ?_)) ?_)
  · simp only [f1, hC1]
    rw [eLpNorm_const _ hqne (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow,
      mul_one, Real.enorm_of_nonneg (mul_nonneg ha0 (by linarith))]
  · have h1 : eLpNorm f2 (ENNReal.ofReal q) P = ENNReal.ofReal a * eLpNorm R (ENNReal.ofReal q) P := by
      have h2 : f2 = a • R := by funext x; simp [f2]
      rw [h2, eLpNorm_const_smul, Real.enorm_of_nonneg ha0]
    have h3 : eLpNorm R (ENNReal.ofReal q) P ≤ ENNReal.ofReal (CR ^ (1/q)) := by
      have h4 : eLpNorm R (ENNReal.ofReal q) P
          = eLpNorm (fun y : Fin k × Fin n × Fin n → ℝ => R1 s A (n-1) y / n) (ENNReal.ofReal q)
              (Measure.pi fun _ => expMeasure 1) :=
        eLpNorm_comp_measurePreserving hR1m.aestronglyMeasurable hsnd
      obtain ⟨-, -, r3, r4⟩ := hR n hn0
      rw [h4, eLpNorm_eq_lintegral_rpow_enorm_toReal hqne ENNReal.ofReal_ne_top
        hR1m.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
      have h5 : ∫⁻ y : Fin k × Fin n × Fin n → ℝ, ‖R1 s A (n-1) y / n‖ₑ ^ q
          ∂(Measure.pi fun _ => expMeasure 1)
          = ENNReal.ofReal (∫ y : Fin k × Fin n × Fin n → ℝ, (R1 s A (n-1) y / n) ^ q
            ∂(Measure.pi fun _ => expMeasure 1)) := by
        rw [ofReal_integral_eq_lintegral_ofReal r3
          (ae_of_all _ fun y => Real.rpow_nonneg (hR10 y) _)]
        refine lintegral_congr fun y => ?_
        rw [Real.enorm_of_nonneg (hR10 y), ENNReal.ofReal_rpow_of_nonneg (hR10 y) hq0.le]
      rw [h5, ← ENNReal.ofReal_rpow_of_nonneg hCR.le (by positivity)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal r4) (by positivity)
    rw [h1, hC2, ENNReal.ofReal_mul ha0]
    gcongr
  · simp only [f3, hC3]
    rw [eLpNorm_indicator_const hBm.nullMeasurableSet hqne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq0.le,
      Real.enorm_of_nonneg (by positivity : 0 ≤ (n:ℝ) ^ (1/s + 1) * Z')]
    have h1 : P B ≤ ENNReal.ofReal (8 * (1 / (n:ℝ)) ^ K) := by
      rw [hB, measure_toMeasurable, ← ofReal_measureReal (μ := P)]
      exact ENNReal.ofReal_le_ofReal h𝒢
    have h2 : (8 * (1 / (n:ℝ)) ^ K) ^ (1/q) ≤ 8 ^ (1/q) * ((n:ℝ) ^ (1/s + 1))⁻¹ := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [one_div (n:ℝ), inv_pow, Real.inv_rpow (by positivity),
        ← Real.rpow_natCast (n:ℝ) K, ← Real.rpow_mul hn'.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hn' _) (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
      rw [mul_one_div, le_div_iff₀ hq0, mul_comm]; exact hKq
    refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h1 (by positivity))).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    have : (n:ℝ) ^ (1/s + 1) ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
    field_simp

/-! ## Convergence in `L^p` -/

/-- **Theorem 1 for bounded costs.** -/
theorem bounded_limit (hs : 0 < s) (hρ : IsCostLaw s ρ) {Z : ℝ} (hZ : ρ (Set.Ioi Z) = 0)
    (hμ : IsSolution 2 s μ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    Tendsto (fun n : ℕ => eLpNorm (fun z => (n:ℝ) ^ (1/s - 1) * tourCost z - beta s μ) p
      (costs n ρ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => eLpNorm (fun z => (n:ℝ) ^ (1/s - 1) * factorCost z - beta s μ) p
      (costs n ρ)) atTop (𝓝 0) := by
  have := hρ.prob
  have hβ := beta_pos (r := 2) (by norm_num) hs hμ
  set β := beta s μ with hβd
  set q : ℝ := p.toReal + 1 with hq
  have hq1 : 1 ≤ q := by rw [hq]; linarith [ENNReal.toReal_nonneg (a := p)]
  have hpq : p < ENNReal.ofReal q := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by rw [hq]; linarith)
  have hq1' : (1:ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
  have hqne : ENNReal.ofReal q ≠ 0 := (zero_lt_one.trans_le hq1').ne'
  obtain ⟨C, hC, hmom⟩ := moment_tour hs hρ hZ hq1
  have hmT : ∀ n : ℕ, Measurable fun z : Sym2 (Fin n) → ℝ => (n:ℝ) ^ (1/s - 1) * tourCost z :=
    fun n => measurable_leastCost.const_mul _
  have hmF : ∀ n : ℕ, Measurable fun z : Sym2 (Fin n) → ℝ => (n:ℝ) ^ (1/s - 1) * factorCost z :=
    fun n => measurable_leastCost.const_mul _
  have hC' : C + ENNReal.ofReal β ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC, ENNReal.ofReal_ne_top⟩
  have hsub : ∀ (n : ℕ) (f : (Sym2 (Fin n) → ℝ) → ℝ), Measurable f →
      eLpNorm (fun z => f z - β) (ENNReal.ofReal q) (costs n ρ)
        ≤ eLpNorm f (ENNReal.ofReal q) (costs n ρ) + ENNReal.ofReal β := by
    intro n f hf
    refine (eLpNorm_sub_le (f := f) (g := fun _ => β) hq1').trans ?_
    rw [eLpNorm_const _ hqne (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow,
      mul_one, Real.enorm_of_nonneg hβ.le]
  have hsum : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      costs n ρ {z | β + ε < (n:ℝ) ^ (1/s - 1) * tourCost z}
      + costs n ρ {z | (n:ℝ) ^ (1/s - 1) * factorCost z < β - ε}) atTop (𝓝 0) := by
    intro ε hε
    have := (upper_tour hs hρ hZ hμ hε).add (lower_factor hs hρ hμ hε)
    rwa [add_zero] at this
  have key : ∀ (n : ℕ) (ε : ℝ), 3 ≤ n → ∀ Y : (Sym2 (Fin n) → ℝ) → ℝ,
      (∀ z, (n:ℝ) ^ (1/s - 1) * factorCost z ≤ Y z) →
      (∀ z, Y z ≤ (n:ℝ) ^ (1/s - 1) * tourCost z) →
      costs n ρ {z | ε < |Y z - β|}
        ≤ costs n ρ {z | β + ε < (n:ℝ) ^ (1/s - 1) * tourCost z}
          + costs n ρ {z | (n:ℝ) ^ (1/s - 1) * factorCost z < β - ε} := by
    intro n ε hn Y h1 h2
    have hss : {z : Sym2 (Fin n) → ℝ | ε < |Y z - β|}
        ⊆ {z | β + ε < (n:ℝ) ^ (1/s - 1) * tourCost z}
          ∪ {z | (n:ℝ) ^ (1/s - 1) * factorCost z < β - ε} := by
      intro z hz
      replace hz : ε < |Y z - β| := hz
      refine (Set.mem_union _ _ _).2 ?_
      rcases lt_abs.1 hz with h | h
      · have h3 : β + ε < Y z := by linarith
        exact Or.inl (lt_of_lt_of_le h3 (h2 z))
      · have h3 : Y z < β - ε := by linarith
        exact Or.inr (lt_of_le_of_lt (h1 z) h3)
    exact (measure_mono hss).trans (measure_union_le _ _)
  have hle : ∀ n : ℕ, 3 ≤ n → ∀ z : Sym2 (Fin n) → ℝ,
      (n:ℝ) ^ (1/s - 1) * factorCost z ≤ (n:ℝ) ^ (1/s - 1) * tourCost z := fun n hn z =>
    mul_le_mul_of_nonneg_left (factorCost_le_tourCost hn z)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  -- shift to `n ≥ 3`
  have shift : ∀ u : ℕ → ℝ≥0∞, Tendsto (fun n => u (n+3)) atTop (𝓝 0) →
      Tendsto u atTop (𝓝 0) := fun u h => (tendsto_add_atTop_iff_nat 3).1 h
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hmom
  constructor
  · refine tendsto_eLpNorm_of_moment (f := fun n z => (n:ℝ) ^ (1/s - 1) * tourCost z - β)
      (P := fun n => costs n ρ) (fun n => (hmT n).sub_const β) hpq hC' ?_ ?_ hp1
    · filter_upwards [hmom] with n hn
      exact (hsub n _ (hmT n)).trans (add_le_add hn le_rfl)
    · intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsum ε hε)
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      exact key n ε hn _ (hle n hn) fun _ => le_rfl
  · have hF : ∀ᶠ n : ℕ in atTop,
        eLpNorm (fun z => (n:ℝ) ^ (1/s - 1) * factorCost z) (ENNReal.ofReal q) (costs n ρ) ≤ C := by
      filter_upwards [hmom, eventually_ge_atTop 3] with n hn h3
      refine le_trans (eLpNorm_mono_ae_real (hmF n).aestronglyMeasurable ?_) hn
      filter_upwards [costs_ae_nonneg hρ n] with z hz
      have h0 : 0 ≤ (n:ℝ) ^ (1/s - 1) * factorCost z :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (leastCost_nonneg hz)
      rw [Real.norm_of_nonneg h0]
      exact hle n h3 z
    refine tendsto_eLpNorm_of_moment (f := fun n z => (n:ℝ) ^ (1/s - 1) * factorCost z - β)
      (P := fun n => costs n ρ) (fun n => (hmF n).sub_const β) hpq hC' ?_ ?_ hp1
    · filter_upwards [hF] with n hn
      exact (hsub n _ (hmF n)).trans (add_le_add hn le_rfl)
    · intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsum ε hε)
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      exact key n ε hn _ (fun _ => le_rfl) (hle n hn)

end Tours
