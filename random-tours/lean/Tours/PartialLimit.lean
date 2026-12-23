module

public import Tours.EdgeLimit

/-!
# Partial factors in regular graphs (Proposition 4.1)

The factor `fac` given by the messages of depth `k` has a gain per vertex close to `gLim`, and
the error `cerr` of the certificate is small in mean, in all regular graphs of large degree.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace Tours

variable {r : ℕ} {s L : ℝ}

/-! ## The function `Phi` -/

lemma rpow_lt_iff (hs : 0 < s) {v c : ℝ} (hv : 0 < v) : v ^ (1/s) < c ↔ v < ppow s c := by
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

lemma Phi_eq (hs : 0 < s) (φ : ℝ → ℝ) (c : ℝ) :
    Phi s φ c = ∫ v in Set.Ioo 0 (ppow s c), φ (v ^ (1/s)) := by
  unfold Phi
  have h1 : ∀ v ∈ Set.Ioi (0:ℝ), (Set.Iio c).indicator φ (v ^ (1/s))
        = (Set.Ioo 0 (ppow s c)).indicator (fun v => φ (v ^ (1/s))) v := by
    intro v (hv : 0 < v)
    by_cases h : v ^ (1/s) < c
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 h), Set.indicator_of_mem]
      exact ⟨hv, (rpow_lt_iff hs hv).1 h⟩
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_notMem]
      exact fun h' => h ((rpow_lt_iff hs hv).2 h'.2)
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Ioo]
  have h2 : Set.Ioi 0 ∩ Set.Ioo 0 (ppow s c) = Set.Ioo 0 (ppow s c) :=
    Set.inter_eq_right.2 fun x hx => hx.1
  rw [h2]

lemma Phi_id (hs : 0 < s) (c : ℝ) : Phi s (fun w => w) c = s / (s + 1) * ppow (s + 1) c := by
  rw [Phi_eq hs, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (ppow_nonneg _ _), integral_rpow (Or.inl (by
      have : 0 < 1/s := by positivity
      linarith))]
  have h1 : (0:ℝ) ^ (1/s + 1) = 0 := Real.zero_rpow (by positivity)
  have h2 : (ppow s c) ^ (1/s + 1) = ppow (s+1) c := by
    unfold ppow
    rw [← Real.rpow_mul (le_max_right _ _)]
    congr 1; field_simp; ring
  rw [h1, h2]; field_simp; ring

/-- The gain of an edge. -/
def gainφ (L : ℝ) (w : ℝ) : ℝ := 2 * L - max w 0

lemma Phi_gain (hs : 0 < s) (L c : ℝ) :
    Phi s (gainφ L) c = 2 * L * ppow s c - s / (s + 1) * ppow (s + 1) c := by
  have e1 : ∀ c, Phi s (gainφ L) c = ∫ v in Set.Ioo 0 (ppow s c), (2 * L - v ^ (1/s)) := by
    intro c
    rw [Phi_eq hs]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    unfold gainφ
    rw [max_eq_left (Real.rpow_nonneg hv.1.le _)]
  rw [e1, ← Phi_id hs, Phi_eq hs, integral_sub]
  · simp [ppow_nonneg]; ring
  · exact integrableOn_const (by simp)
  · have : IntegrableOn (fun v : ℝ => v ^ (1/s)) (Set.Icc 0 (ppow s c)) :=
      (Real.continuous_rpow_const (by positivity)).continuousOn.integrableOn_Icc
    exact this.mono_set Set.Ioo_subset_Icc_self

/-- The limit of the gain per vertex. -/
noncomputable def gLim (r : ℕ) (s L : ℝ) : ℝ :=
  1 / 2 * ∫ x, Phi s (gainφ L) (Ulim r s L x.1 + Ulim r s L x.2) ∂(gam r).prod (gam r)

lemma tendsto_bounded_double (hr1 : 1 ≤ r) {f : ℝ → ℝ} (hf : Continuous f)
    {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} (hu : ∀ n, Good L (u n))
    (huv : ∀ᵐ t ∂gam r, Tendsto (fun n => u n t) atTop (𝓝 (v t))) :
    Tendsto (fun n => ∫ x, f (u n x.1 + u n x.2) ∂(gam r).prod (gam r)) atTop
      (𝓝 (∫ x, f (v x.1 + v x.2) ∂(gam r).prod (gam r))) := by
  have := isProb_gam hr1
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(2*L)) (b := 2*L)).exists_bound_of_continuousOn
    hf.continuousOn
  have f1 := Measure.quasiMeasurePreserving_fst (μ := gam r) (ν := gam r) |>.ae huv
  have f2 := Measure.quasiMeasurePreserving_snd (μ := gam r) (ν := gam r) |>.ae huv
  refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun x => hB _ ?_) ?_
  · exact (hf.measurable.comp (((hu n).meas.comp measurable_fst).add
      ((hu n).meas.comp measurable_snd))).aestronglyMeasurable
  · constructor <;> linarith [(hu n).lo x.1, (hu n).lo x.2, (hu n).hi x.1, (hu n).hi x.2]
  · filter_upwards [f1, f2] with x h1 h2
    exact (hf.tendsto _).comp (h1.add h2)

/-- The three sums over the edges used below, as functions of the costs. -/
noncomputable def edgeSum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : ℝ) (φ : ℝ → ℝ) (S : ℝ → Set ℝ) (m : V → V → ℝ)
    (W : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, (S (symF m e)).indicator φ (W e)

section
variable (hr1 : 1 ≤ r) (hs : 0 < s) (hL : 0 ≤ L) {ρ : Measure ℝ} (hρ : IsCostLaw s ρ)

include hr1 hs hL hρ in
/-- Uniform limit of a sum over the edges `e` with `W_e < X + X'`. -/
theorem edgeSum_limit {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ : ContinuousOn φ (Set.Ici 0))
    {B : ℝ} (hB : ∀ x ≤ 2 * L, |φ x| ≤ B) (k : ℕ) (b : Bool) {S : ℝ → Set ℝ}
    (hS : (∀ c, S c = Set.Iio (min (2*L) c)) ∨ ∀ c, S c = Set.Iic (min (2*L) c))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n+1) →
      Integrable (fun W => edgeSum G L φ S (msg G L r W k b) W)
        (Measure.pi fun _ => rsc s ρ (n+1)) ∧
      |∫ W, edgeSum G L φ S (msg G L r W k b) W ∂(Measure.pi fun _ => rsc s ρ (n+1))
        - N * (1 / 2 * ∫ x, Phi s φ (ext r s L k b x.1 + ext r s L k b x.2)
          ∂(gam r).prod (gam r))| ≤ ε * N := by
  have hpr := fun n => isProb_rsc hρ (n+1)
  obtain ⟨C, hC, hmass⟩ := rsc_mass hs hρ
  set Lam := C * (2 * L) ^ s with hLam
  have hLam0 : 0 ≤ Lam := by positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by linarith))
  have hSle : ∀ c w, w ∈ S c → w ≤ 2 * L := fun c w hw => by
    rcases hS with h | h <;> rw [h] at hw
    exacts [(le_of_lt hw).trans (min_le_left _ _), le_trans hw (min_le_left _ _)]
  set F : ℝ × ℝ × ℝ → ℝ := fun x => (S (x.2.1 + x.2.2)).indicator φ x.1 with hF
  have hSm : MeasurableSet {x : ℝ × ℝ × ℝ | x.1 ∈ S (x.2.1 + x.2.2)} := by
    rcases hS with h | h
    · simp_rw [h]
      exact measurableSet_lt measurable_fst
        (measurable_const.min (measurable_snd.fst.add measurable_snd.snd))
    · simp_rw [h]
      exact measurableSet_le measurable_fst
        (measurable_const.min (measurable_snd.fst.add measurable_snd.snd))
  have hFm : Measurable F := by
    have : F = {x : ℝ × ℝ × ℝ | x.1 ∈ S (x.2.1 + x.2.2)}.indicator fun x => φ x.1 := by
      ext x
      by_cases h : x.1 ∈ S (x.2.1 + x.2.2)
      · simp only [hF]
        rw [Set.indicator_of_mem h, Set.indicator_of_mem
          (s := {x : ℝ × ℝ × ℝ | x.1 ∈ S (x.2.1 + x.2.2)}) h]
      · simp only [hF]
        rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (s := {x : ℝ × ℝ × ℝ | x.1 ∈ S (x.2.1 + x.2.2)}) h]
    rw [this]; exact (hφm.comp measurable_fst).indicator hSm
  have hFB : ∀ x, |F x| ≤ B := fun x => by
    simp only [hF]
    by_cases h : x.1 ∈ S (x.2.1 + x.2.2)
    · rw [Set.indicator_of_mem h]; exact hB _ (hSle _ _ h)
    · rw [Set.indicator_of_notMem h, abs_zero]; exact hB0
  have hF0 : ∀ x, 2 * L < x.1 → F x = 0 := fun x hx => by
    simp only [hF]
    exact Set.indicator_of_notMem (fun h => absurd (hSle _ _ h) (not_le.2 hx)) _
  have ht := tendsto_tree hr1 hs hL hρ hφm hφ (B := B) (fun x _ h => hB x h) k b hS
  have h1 := (ht.const_mul (1/2)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have h2 : Tendsto (fun n : ℕ => B * Lam ^ 2 * Ccoll Lam k / ((n+1 : ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
  filter_upwards [h1, h2.eventually (gt_mem_nhds (half_pos hε))] with n hn1 hn2 N G _ hG
  obtain ⟨hi, hle⟩ := transfer_sum hr1 hL hG hLam0 (hmass (n+1) (2*L) (Nat.succ_pos n)
    (by linarith)) hFm hFB hF0 k b b
    (Φ := fun W e => (S (symF (msg G L r W k b) e)).indicator φ (W e)) (fun W v u => rfl)
  refine ⟨hi, ?_⟩
  rw [Fintype.card_fin] at hle
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  change dist _ _ < _ at hn1
  rw [Real.dist_eq] at hn1
  set I := ∫ x, F x ∂(rsc s ρ (n+1)).prod ((tl (rsc s ρ (n+1)) n L r k b).prod
      (tl (rsc s ρ (n+1)) n L r k b)) with hI
  set J := ∫ x, Phi s φ (ext r s L k b x.1 + ext r s L k b x.2) ∂(gam r).prod (gam r) with hJ
  change |1/2 * (((n+1 : ℕ):ℝ) * I) - 1/2 * J| < _ at hn1
  change |∫ W, edgeSum G L φ S (msg G L r W k b) W ∂_ - _| ≤ _ at hle
  have h3 : |(N:ℝ) * (((n+1 : ℕ):ℝ) / 2 * I) - N * (1/2 * J)| ≤ N * (ε/2) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hN]
    refine mul_le_mul_of_nonneg_left ?_ hN
    refine le_trans (le_of_eq ?_) hn1.le
    congr 1; ring
  have h4 : (N:ℝ) * (B * Lam ^ 2 * Ccoll Lam k / ((n+1 : ℕ):ℝ)) ≤ N * (ε/2) :=
    mul_le_mul_of_nonneg_left hn2.le hN
  calc _ ≤ _ := abs_sub_le _ ((N:ℝ) * (((n+1 : ℕ):ℝ) / 2 * I)) _
    _ ≤ N * (ε/2) + N * (ε/2) := add_le_add (hle.trans h4) h3
    _ = _ := by ring

/-- The sum of the messages over the open edges. -/
noncomputable def meanSum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : ℝ) (m : V → V → ℝ) (W : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, (Set.Iic (2*L)).indicator
    (fun _ => max (-(2*L)) (min (2*L) (symF m e))) (W e)

include hr1 hs hL hρ in
theorem meanSum_limit (k : ℕ) (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n+1) →
      Integrable (fun W => meanSum G L (msg G L r W k b) W)
        (Measure.pi fun _ => rsc s ρ (n+1)) ∧
      |∫ W, meanSum G L (msg G L r W k b) W ∂(Measure.pi fun _ => rsc s ρ (n+1))
        - N * ((2*L)^s * ∫ t, ext r s L k b t ∂gam r)| ≤ ε * N := by
  have hpr := fun n => isProb_rsc hρ (n+1)
  obtain ⟨C, hC, hmass⟩ := rsc_mass hs hρ
  set Lam := C * (2 * L) ^ s with hLam
  have hLam0 : 0 ≤ Lam := by positivity
  set F : ℝ × ℝ × ℝ → ℝ := fun x => (Set.Iic (2*L)).indicator
        (fun _ => max (-(2*L)) (min (2*L) (x.2.1 + x.2.2))) x.1 with hF
  have hFm : Measurable F := by
    have hSm : MeasurableSet {x : ℝ × ℝ × ℝ | x.1 ≤ 2*L} :=
      measurableSet_le measurable_fst measurable_const
    have : F = {x : ℝ × ℝ × ℝ | x.1 ≤ 2*L}.indicator
        fun x => max (-(2*L)) (min (2*L) (x.2.1 + x.2.2)) := by
      ext x
      by_cases h : x.1 ≤ 2*L
      · simp only [hF]
        rw [Set.indicator_of_mem (Set.mem_Iic.2 h),
          Set.indicator_of_mem (s := {x : ℝ × ℝ × ℝ | x.1 ≤ 2*L}) h]
      · simp only [hF]
        rw [Set.indicator_of_notMem (by simpa using h),
          Set.indicator_of_notMem (s := {x : ℝ × ℝ × ℝ | x.1 ≤ 2*L}) h]
    rw [this]; exact Measurable.indicator (by fun_prop) hSm
  have hFB : ∀ x, |F x| ≤ 2*L := fun x => by
    simp only [hF]
    by_cases h : x.1 ≤ 2*L
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · rw [Set.indicator_of_notMem (by simpa using h), abs_zero]; linarith
  have hF0 : ∀ x, 2 * L < x.1 → F x = 0 := fun x hx => by
    simp only [hF]
    exact Set.indicator_of_notMem (by simpa using hx) _
  have ht := tendsto_tree_mean hr1 hs hL hρ k b
  have h1 := (ht.const_mul (1/2)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have h2 : Tendsto (fun n : ℕ => 2*L * Lam ^ 2 * Ccoll Lam k / ((n+1 : ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
  filter_upwards [h1, h2.eventually (gt_mem_nhds (half_pos hε))] with n hn1 hn2 N G _ hG
  obtain ⟨hi, hle⟩ := transfer_sum hr1 hL hG hLam0 (hmass (n+1) (2*L) (Nat.succ_pos n)
    (by linarith)) hFm hFB hF0 k b b
    (Φ := fun W e => (Set.Iic (2*L)).indicator
      (fun _ => max (-(2*L)) (min (2*L) (symF (msg G L r W k b) e))) (W e)) (fun W v u => rfl)
  refine ⟨hi, ?_⟩
  rw [Fintype.card_fin] at hle
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  change dist _ _ < _ at hn1
  rw [Real.dist_eq] at hn1
  set I := ∫ x, F x ∂(rsc s ρ (n+1)).prod ((tl (rsc s ρ (n+1)) n L r k b).prod
      (tl (rsc s ρ (n+1)) n L r k b)) with hI
  set J := ∫ t, ext r s L k b t ∂gam r with hJ
  change |1/2 * (((n+1 : ℕ):ℝ) * I) - 1/2 * ((2*L)^s * (2 * J))| < _ at hn1
  change |∫ W, meanSum G L (msg G L r W k b) W ∂_ - _| ≤ _ at hle
  have h3 : |(N:ℝ) * (((n+1 : ℕ):ℝ) / 2 * I) - N * ((2*L)^s * J)| ≤ N * (ε/2) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hN]
    refine mul_le_mul_of_nonneg_left ?_ hN
    refine le_trans (le_of_eq ?_) hn1.le
    congr 1; ring
  have h4 : (N:ℝ) * (2*L * Lam ^ 2 * Ccoll Lam k / ((n+1 : ℕ):ℝ)) ≤ N * (ε/2) :=
    mul_le_mul_of_nonneg_left hn2.le hN
  calc _ ≤ _ := abs_sub_le _ ((N:ℝ) * (((n+1 : ℕ):ℝ) / 2 * I)) _
    _ ≤ N * (ε/2) + N * (ε/2) := add_le_add (hle.trans h4) h3
    _ = _ := by ring

end

/-! ## The gain and the error -/

lemma gain_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Sym2 V → ℝ} (hW : ∀ e, 0 ≤ W e) {q : V → V → ℝ} (hq : ∀ v u, q v u ≤ L) :
    ∑ e ∈ fac G W q, (2 * L - W e)
      = edgeSum G L (gainφ L) (fun c => Set.Iio (min (2*L) c)) q W := by
  unfold edgeSum fac
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  have h1 : symF q e ≤ 2 * L := by
    induction e using Sym2.ind with
    | _ a b => simp only [symF_mk]; linarith [hq a b, hq b a]
  beta_reduce
  rw [min_eq_right h1]
  by_cases h : W e < symF q e
  · rw [if_pos h, Set.indicator_of_mem (Set.mem_Iio.2 h)]
    unfold gainφ; rw [max_eq_left (hW e)]
  · rw [if_neg h, Set.indicator_of_notMem (by simpa using h)]

lemma cerr_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Sym2 V → ℝ} {q p : V → V → ℝ} (hq : ∀ v u, |q v u| ≤ L)
    (hp : ∀ v u, |p v u| ≤ L) (hqp : ∀ v u, q v u ≤ p v u) :
    cerr G L W q p = 2 * (meanSum G L p W - meanSum G L q W)
      + 4 * L * (edgeSum G L (fun _ => 1) (fun c => Set.Iic (min (2*L) c)) p W
        - edgeSum G L (fun _ => 1) (fun c => Set.Iio (min (2*L) c)) q W) := by
  have hsym : ∀ m : V → V → ℝ, (∀ v u, |m v u| ≤ L) → ∀ e, |symF m e| ≤ 2 * L := by
    intro m hm e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [symF_mk]
      exact (abs_add_le _ _).trans (by linarith [hm a b, hm b a])
  unfold cerr
  congr 2
  · unfold meanSum
    rw [sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    have h1 := abs_le.1 (hsym p hp e); have h2 := abs_le.1 (hsym q hq e)
    by_cases h : W e ≤ 2 * L
    · rw [if_pos h, Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_mem
        (Set.mem_Iic.2 h), min_eq_right h1.2, min_eq_right h2.2, max_eq_right h1.1,
        max_eq_right h2.1]
      induction e using Sym2.ind with
      | _ a b => simp only [symF_mk]; ring
    · rw [if_neg h, Set.indicator_of_notMem (by simpa using h),
        Set.indicator_of_notMem (by simpa using h), sub_zero]
  · have hsub : fac G W q ⊆ facP G W p := by
      intro e he
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      refine mem_filter.2 ⟨h1, ?_⟩
      induction e using Sym2.ind with
      | _ a b => simp only [symF_mk] at h2 ⊢; linarith [hqp a b, hqp b a]
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    congr 1
    · unfold facP edgeSum
      rw [card_filter]; push_cast
      refine sum_congr rfl fun e _ => ?_
      beta_reduce
      rw [min_eq_right (abs_le.1 (hsym p hp e)).2]
      by_cases h : W e ≤ symF p e <;> simp [h]
    · unfold fac edgeSum
      rw [card_filter]; push_cast
      refine sum_congr rfl fun e _ => ?_
      beta_reduce
      rw [min_eq_right (abs_le.1 (hsym q hq e)).2]
      by_cases h : W e < symF q e <;> simp [h]

lemma ae_pi_nonneg {ρ : Measure ℝ} (hρ : IsCostLaw s ρ) (d : ℕ) {ι : Type*} [Fintype ι] :
    ∀ᵐ W ∂(Measure.pi fun _ : ι => rsc s ρ d), ∀ e, 0 ≤ W e := by
  have := isProb_rsc hρ d
  exact ae_all_iff.2 fun e => (measurePreserving_eval (fun _ : ι => rsc s ρ d)
    e).quasiMeasurePreserving.ae (rsc_ae_nonneg hρ d)

/-- **Proposition 4.1**, in the form of a certified almost optimal factor. -/
theorem partial_limit (hr1 : 1 ≤ r) (hs : 0 < s) (hL : 0 ≤ L) {ρ : Measure ℝ}
    (hρ : IsCostLaw s ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) (G : SimpleGraph (Fin N))
      [DecidableRel G.Adj], G.IsRegularOfDegree (n+1) →
      Integrable (fun W => ∑ e ∈ fac G W (msg G L r W (k+1) false), (2 * L - W e))
        (Measure.pi fun _ => rsc s ρ (n+1)) ∧
      Integrable (fun W => cerr G L W (msg G L r W (k+1) false) (msg G L r W (k+1) true))
        (Measure.pi fun _ => rsc s ρ (n+1)) ∧
      |∫ W, ∑ e ∈ fac G W (msg G L r W (k+1) false), (2 * L - W e)
        ∂(Measure.pi fun _ => rsc s ρ (n+1)) - N * gLim r s L| ≤ ε * N ∧
      ∫ W, cerr G L W (msg G L r W (k+1) false) (msg G L r W (k+1) true)
        ∂(Measure.pi fun _ => rsc s ρ (n+1)) ≤ ε * N := by
  have := isProb_gam hr1
  have hcg : Continuous (Phi s (gainφ L)) := by
    rw [funext (Phi_gain hs L)]
    exact ((continuous_ppow hs).const_mul _).sub ((continuous_ppow (by linarith)).const_mul _)
  have hc1 : Continuous (Phi s fun _ => 1) := by
    rw [funext (Phi_one hs)]; exact continuous_ppow hs
  have hgood := fun b k => good_ext (r := r) hr1 hs hL k b
  have hVU : ∀ᵐ t ∂gam r, Tendsto (fun k => ext r s L k true t) atTop (𝓝 (Ulim r s L t)) := by
    filter_upwards [collapse hr1 hs hL] with t ht
    rw [ht]; exact tendsto_V hr1 hs hL t
  have hUU : ∀ᵐ t ∂gam r, Tendsto (fun k => ext r s L k false t) atTop (𝓝 (Ulim r s L t)) :=
    ae_of_all _ (tendsto_U hr1 hs hL)
  -- the limits in `k`
  have l1 := (tendsto_bounded_double hr1 hcg (hgood false) hUU).const_mul (1/2)
  have l2 := (tendsto_bounded_double hr1 hc1 (hgood false) hUU).const_mul (1/2)
  have l3 := (tendsto_bounded_double hr1 hc1 (hgood true) hVU).const_mul (1/2)
  have lm : ∀ b, (∀ᵐ t ∂gam r, Tendsto (fun k => ext r s L k b t) atTop
      (𝓝 (Ulim r s L t))) → Tendsto (fun k => (2*L)^s * ∫ t, ext r s L k b t ∂gam r) atTop
      (𝓝 ((2*L)^s * ∫ t, Ulim r s L t ∂gam r)) := fun b hb =>
    (tendsto_integral_of_dominated_convergence (fun _ => L)
      (fun k => (hgood b k).meas.aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun t => abs_le.2 ⟨(hgood b k).lo t, (hgood b k).hi t⟩)
      hb).const_mul _
  have l4 := lm false hUU
  have l5 := lm true hVU
  have lerr := ((l5.sub l4).const_mul 2).add ((l3.sub l2).const_mul (4*L))
  simp only [sub_self, mul_zero, add_zero] at lerr
  have m1 := (tendsto_add_atTop_iff_nat 1).2 l1
  have m2 := (tendsto_add_atTop_iff_nat 1).2 lerr
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((m1.eventually (Metric.ball_mem_nhds _
    (half_pos hε))).and (m2.eventually (gt_mem_nhds (half_pos hε))))
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨hk1, hk2⟩ := hk₀ k hk
  set η := ε / (8 + 16 * L) with hη
  have hη0 : 0 < η := by positivity
  have hgainB : ∀ x ≤ 2 * L, |gainφ L x| ≤ 2 * L := by
    intro x hx
    unfold gainφ
    rw [abs_le]; constructor <;> linarith [le_max_right x 0, max_le hx (by linarith : 0 ≤ 2*L)]
  have hgm : Measurable (gainφ L) := by unfold gainφ; fun_prop
  have hgc : Continuous (gainφ L) := by unfold gainφ; fun_prop
  filter_upwards [edgeSum_limit hr1 hs hL hρ hgm hgc.continuousOn hgainB (k+1) false
      (Or.inl fun _ => rfl) (half_pos hε),
    edgeSum_limit hr1 hs hL hρ (φ := fun _ => 1) measurable_const continuousOn_const
      (B := 1) (by simp) (k+1) false (Or.inl fun _ => rfl) hη0,
    edgeSum_limit hr1 hs hL hρ (φ := fun _ => 1) measurable_const continuousOn_const
      (B := 1) (by simp) (k+1) true (Or.inr fun _ => rfl) hη0,
    meanSum_limit hr1 hs hL hρ (k+1) false hη0,
    meanSum_limit hr1 hs hL hρ (k+1) true hη0] with n g1 g2 g3 g4 g5 N G _ hG
  obtain ⟨i1, e1⟩ := g1 N G hG
  obtain ⟨i2, e2⟩ := g2 N G hG
  obtain ⟨i3, e3⟩ := g3 N G hG
  obtain ⟨i4, e4⟩ := g4 N G hG
  obtain ⟨i5, e5⟩ := g5 N G hG
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  set P : Measure (Sym2 (Fin N) → ℝ) := Measure.pi fun _ => rsc s ρ (n+1) with hP
  have hae1 : (fun W => ∑ e ∈ fac G W (msg G L r W (k+1) false), (2 * L - W e)) =ᵐ[P]
      fun W => edgeSum G L (gainφ L) (fun c => Set.Iio (min (2*L) c))
        (msg G L r W (k+1) false) W := by
    filter_upwards [ae_pi_nonneg hρ (n+1)] with W hW
    exact gain_eq hW fun v u => (msg_mem hr1 hL hW _ _ v u).2
  have hae2 : (fun W => cerr G L W (msg G L r W (k+1) false) (msg G L r W (k+1) true)) =ᵐ[P]
      fun W => 2 * (meanSum G L (msg G L r W (k+1) true) W
          - meanSum G L (msg G L r W (k+1) false) W)
        + 4 * L * (edgeSum G L (fun _ => 1) (fun c => Set.Iic (min (2*L) c))
            (msg G L r W (k+1) true) W
          - edgeSum G L (fun _ => 1) (fun c => Set.Iio (min (2*L) c))
            (msg G L r W (k+1) false) W) := by
    filter_upwards [ae_pi_nonneg hρ (n+1)] with W hW
    exact cerr_eq (fun v u => abs_le.2 (msg_mem hr1 hL hW _ _ v u))
      (fun v u => abs_le.2 (msg_mem hr1 hL hW _ _ v u)) (msg_le hr1 hL hW _)
  have ic : Integrable (fun W => 2 * (meanSum G L (msg G L r W (k+1) true) W
          - meanSum G L (msg G L r W (k+1) false) W)
        + 4 * L * (edgeSum G L (fun _ => 1) (fun c => Set.Iic (min (2*L) c))
            (msg G L r W (k+1) true) W
          - edgeSum G L (fun _ => 1) (fun c => Set.Iio (min (2*L) c))
            (msg G L r W (k+1) false) W)) P :=
    ((i5.sub i4).const_mul 2).add ((i3.sub i2).const_mul (4*L))
  refine ⟨i1.congr hae1.symm, ic.congr hae2.symm, ?_, ?_⟩
  · rw [integral_congr_ae hae1]
    have t2 : |(N:ℝ) * (1 / 2 * ∫ x, Phi s (gainφ L) (ext r s L (k+1) false x.1
        + ext r s L (k+1) false x.2) ∂(gam r).prod (gam r)) - N * gLim r s L| ≤ (ε/2) * N := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hN, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hN
      have := hk1
      rw [Real.dist_eq] at this
      exact this.le
    calc _ ≤ _ := abs_sub_le _ _ _
      _ ≤ (ε/2) * N + (ε/2) * N := add_le_add e1 t2
      _ = _ := by ring
  · have j1 : Integrable (fun W => 2 * (meanSum G L (msg G L r W (k+1) true) W
          - meanSum G L (msg G L r W (k+1) false) W)) P := (i5.sub i4).const_mul 2
    have j2 : Integrable (fun W => 4 * L * (edgeSum G L (fun _ => 1)
            (fun c => Set.Iic (min (2*L) c)) (msg G L r W (k+1) true) W
          - edgeSum G L (fun _ => 1) (fun c => Set.Iio (min (2*L) c))
            (msg G L r W (k+1) false) W)) P := (i3.sub i2).const_mul (4*L)
    rw [integral_congr_ae hae2, integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_sub i5 i4, integral_sub i3 i2]
    have a2 := (abs_le.1 e2).1; have a3 := (abs_le.1 e3).2
    have a4 := (abs_le.1 e4).1; have a5 := (abs_le.1 e5).2
    have hηε : η * (8 + 16 * L) = ε := by rw [hη]; field_simp
    set M5 := ∫ W, meanSum G L (msg G L r W (k+1) true) W ∂P
    set M4 := ∫ W, meanSum G L (msg G L r W (k+1) false) W ∂P
    set M3 := ∫ W, edgeSum G L (fun _ => 1) (fun c => Set.Iic (min (2*L) c))
            (msg G L r W (k+1) true) W ∂P
    set M2 := ∫ W, edgeSum G L (fun _ => 1) (fun c => Set.Iio (min (2*L) c))
            (msg G L r W (k+1) false) W ∂P
    have b1 := mul_le_mul_of_nonneg_left (add_le_add a3 (neg_le_neg a2))
      (show 0 ≤ 4 * L by linarith)
    have b2 := mul_le_mul_of_nonneg_right hk2.le hN
    have b3 : ε * N = η * (8 + 16 * L) * N := by rw [hηε]
    have b4 : 0 ≤ η * N := by positivity
    have b5 : 0 ≤ L * (η * N) := by positivity
    nlinarith

end Tours
