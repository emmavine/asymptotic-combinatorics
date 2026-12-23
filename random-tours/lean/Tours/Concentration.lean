module

public import Tours.PartialLimit
public import Tours.McDiarmid
public import Tours.Unique

/-! # Concentration of the optimal gain -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace Tours

/-! ## Independent blocks -/

lemma mp_inj {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] {g : ι → κ} (hg : Function.Injective g) :
    MeasurePreserving (fun (x : κ → α) (i : ι) => x (g i)) (Measure.pi fun _ => ρ)
      (Measure.pi fun _ => ρ) := by
  have hm : Measurable fun (x : κ → α) (i : ι) => x (g i) := by fun_prop
  refine ⟨hm, ?_⟩
  have h0 : iIndepFun (fun (i : κ) (ω : κ → α) => ω i) (Measure.pi fun _ : κ => ρ) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h1 := h0.precomp hg
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply (g i)).aemeasurable).1 h1]
  congr 1; ext1 i
  exact (measurePreserving_eval (fun _ : κ => ρ) (g i)).map_eq

lemma mp_uncurry {N : ℕ} (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun (x : Fin N → Fin N → ℝ) (e : Fin N × Fin N) => x e.1 e.2)
      (Measure.pi fun _ => Measure.pi fun _ => ρ) (Measure.pi fun _ => ρ) := by
  have hm : Measurable fun (x : Fin N → Fin N → ℝ) (e : Fin N × Fin N) => x e.1 e.2 := by
    fun_prop
  refine ⟨hm, (Measure.pi_eq (μ := fun _ : Fin N × Fin N => ρ) fun s hs => ?_).symm⟩
  have hpre : (fun (x : Fin N → Fin N → ℝ) (e : Fin N × Fin N) => x e.1 e.2) ⁻¹' Set.pi Set.univ s
      = Set.pi Set.univ fun i => Set.pi Set.univ fun j => s (i, j) := by ext x; simp [Set.mem_pi]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- The two ends of an edge in increasing order. -/
def ends {N : ℕ} (e : Sym2 (Fin N)) : Fin N × Fin N := (e.inf, e.sup)

lemma ends_injective {N : ℕ} : Function.Injective (ends (N := N)) := by
  intro e e' h
  induction e using Sym2.ind with
  | _ a b =>
    induction e' using Sym2.ind with
    | _ c d =>
      simp only [ends, Sym2.inf_mk, Sym2.sup_mk, Prod.mk.injEq] at h
      rw [Sym2.eq_iff]
      rcases le_total a b with h1 | h1 <;> rcases le_total c d with h2 | h2 <;>
        simp only [inf_eq_left.2, inf_eq_right.2, sup_eq_left.2, sup_eq_right.2, h1, h2] at h <;>
        tauto

lemma ends_mem {N : ℕ} (e : Sym2 (Fin N)) : (ends e).1 ∈ e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [ends, Sym2.inf_mk, Sym2.mem_iff]
    rcases le_total a b with h | h
    · exact Or.inl (inf_eq_left.2 h)
    · exact Or.inr (inf_eq_right.2 h)

/-- McDiarmid's inequality for a function of the costs, one vertex at a time. -/
theorem mcdiarmid_edges {N : ℕ} (hN : 0 < N) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (f : (Sym2 (Fin N) → ℝ) → ℝ) (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    (hbd : ∀ (i : Fin N) (w w' : Sym2 (Fin N) → ℝ), (∀ e, i ∉ e → w e = w' e) →
      |f w - f w'| ≤ c) {a : ℝ} (ha : 0 ≤ a) :
    (Measure.pi fun _ => ρ).real {w | a ≤ f w - ∫ y, f y ∂(Measure.pi fun _ => ρ)}
      ≤ Real.exp (-(2 * a ^ 2) / (N * c ^ 2)) := by
  have hmp := (mp_inj ρ (ends_injective (N := N))).comp (mp_uncurry (N := N) ρ)
  set T : (Fin N → Fin N → ℝ) → Sym2 (Fin N) → ℝ :=
    (fun (x : Fin N × Fin N → ℝ) (e : Sym2 (Fin N)) => x (ends e)) ∘
      fun (x : Fin N → Fin N → ℝ) (e : Fin N × Fin N) => x e.1 e.2 with hT
  have h := mcdiarmid (fun _ : Fin N => Measure.pi fun _ : Fin N => ρ) (fun x => f (T x))
    (hf.comp hmp.measurable) c hc hN (fun i x y hxy => hbd i _ _ fun e he => by
      change x (ends e).1 (ends e).2 = y (ends e).1 (ends e).2
      rw [hxy _ fun h => he (h ▸ ends_mem e)]) a ha
  have e1 : ∫ x, f (T x) ∂(Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => ρ)
      = ∫ y, f y ∂(Measure.pi fun _ => ρ) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
  rw [e1] at h
  have hms : MeasurableSet {w | a ≤ f w - ∫ y, f y ∂(Measure.pi fun _ => ρ)} :=
    measurableSet_le measurable_const (hf.sub_const _)
  rw [measureReal_def, ← hmp.measure_preimage hms.nullMeasurableSet]
  exact h

/-! ## The optimal gain -/

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The partial `r`-factors of `G`. -/
def pfac (r : ℕ) : Finset (Finset (Sym2 V)) :=
  {M ∈ G.edgeFinset.powerset | ∀ v, #{e ∈ M | v ∈ e} ≤ r}

variable {G}

lemma mem_pfac {r : ℕ} {M : Finset (Sym2 V)} :
    M ∈ pfac G r ↔ M ⊆ G.edgeFinset ∧ ∀ v, #{e ∈ M | v ∈ e} ≤ r := by
  unfold pfac; rw [mem_filter, mem_powerset]

lemma empty_mem_pfac (r : ℕ) : ∅ ∈ pfac G r := mem_pfac.2 ⟨empty_subset _, by simp⟩

lemma erase_mem_pfac {r : ℕ} {M T : Finset (Sym2 V)} (h : M ∈ pfac G r) (hT : T ⊆ M) :
    T ∈ pfac G r := by
  obtain ⟨h1, h2⟩ := mem_pfac.1 h
  exact mem_pfac.2 ⟨hT.trans h1, fun v => (card_le_card (filter_subset_filter _ hT)).trans (h2 v)⟩

variable (G) in
/-- The largest gain of a partial `r`-factor. -/
noncomputable def Gmax (r : ℕ) (L : ℝ) (W : Sym2 V → ℝ) : ℝ :=
  (pfac G r).sup' ⟨∅, empty_mem_pfac r⟩ fun M => ∑ e ∈ M, gainφ L (W e)

lemma measurable_Gmax (r : ℕ) (L : ℝ) : Measurable (Gmax G r L) := by
  unfold Gmax gainφ
  have := Finset.measurable_sup' (s := pfac G r) ⟨∅, empty_mem_pfac r⟩
    (f := fun M (W : Sym2 V → ℝ) => ∑ e ∈ M, (2 * L - max (W e) 0))
    fun M _ => Finset.measurable_sum _ fun e _ => by fun_prop
  convert this using 1
  ext W
  exact (Finset.sup'_apply (C := fun _ : Sym2 V → ℝ => ℝ) ⟨∅, empty_mem_pfac r⟩
    (fun M (W : Sym2 V → ℝ) => ∑ e ∈ M, (2 * L - max (W e) 0)) W).symm

lemma Gmax_nonneg (r : ℕ) (L : ℝ) (W : Sym2 V → ℝ) : 0 ≤ Gmax G r L W := by
  have := le_sup' (fun M => ∑ e ∈ M, gainφ L (W e)) (empty_mem_pfac (G := G) r)
  rwa [sum_empty] at this

lemma gainφ_le (L w : ℝ) : gainφ L w ≤ 2 * L := by
  unfold gainφ; linarith [le_max_right w 0]

lemma Gmax_lipschitz {r : ℕ} {L : ℝ} (hL : 0 ≤ L) (i : V) (W W' : Sym2 V → ℝ)
    (h : ∀ e, i ∉ e → W e = W' e) : |Gmax G r L W - Gmax G r L W'| ≤ r * (2 * L) := by
  have key : ∀ W W' : Sym2 V → ℝ, (∀ e, i ∉ e → W e = W' e) →
      Gmax G r L W ≤ Gmax G r L W' + r * (2 * L) := by
    intro W W' h
    refine sup'_le _ _ fun M hM => ?_
    have h1 : ∑ e ∈ M with i ∈ e, gainφ L (W e) ≤ r * (2 * L) := by
      refine (sum_le_card_nsmul _ _ (2 * L) fun e _ => gainφ_le L _).trans ?_
      rw [nsmul_eq_mul]
      have := (mem_pfac.1 hM).2 i
      gcongr
    have h2 : ∑ e ∈ M with i ∉ e, gainφ L (W e) ≤ Gmax G r L W' := by
      rw [sum_congr rfl fun e he => by rw [h e (mem_filter.1 he).2]]
      exact le_sup' (fun M => ∑ e ∈ M, gainφ L (W' e)) (erase_mem_pfac hM (filter_subset _ _))
    rw [← sum_filter_add_sum_filter_not M (fun e => i ∈ e)]
    linarith
  rw [abs_le]
  constructor
  · linarith [key W' W fun e he => (h e he).symm]
  · linarith [key W W' h]

lemma Gmax_le (r : ℕ) {L : ℝ} (hL : 0 ≤ L) (W : Sym2 V → ℝ) :
    Gmax G r L W ≤ r * L * Fintype.card V := by
  refine sup'_le _ _ fun M hM => ?_
  obtain ⟨h1, h2⟩ := mem_pfac.1 hM
  have h3 := sum_deg (fun e he => edge_not_diag G (h1 he)) (fun _ => (1:ℝ))
  have h4 : ∑ e ∈ M, symF (fun _ _ => (1:ℝ)) e = 2 * #M := by
    rw [sum_congr rfl fun e _ => (show symF (fun _ _ => (1:ℝ)) e = 2 by
      induction e using Sym2.ind with
      | _ a b => simp only [symF_mk]; norm_num), sum_const, nsmul_eq_mul]; ring
  rw [h4] at h3
  have h5 : (2 * #M : ℝ) ≤ Fintype.card V * r := by
    rw [h3]
    refine (sum_le_card_nsmul _ _ (r:ℝ) fun v _ => ?_).trans_eq (by simp)
    rw [mul_one]; exact_mod_cast h2 v
  refine (sum_le_card_nsmul _ _ (2 * L) fun e _ => gainφ_le L _).trans ?_
  rw [nsmul_eq_mul]
  nlinarith

end

variable {r : ℕ} {s L : ℝ}

/-- Mean of the optimal gain. -/
theorem Gmax_mean (hr1 : 1 ≤ r) (hs : 0 < s) (hL : 0 ≤ L) {ρ : Measure ℝ}
    (hρ : IsCostLaw s ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n+1) →
      |∫ W, Gmax G r L W ∂(Measure.pi fun _ => rsc s ρ (n+1)) - N * gLim r s L| ≤ ε * N := by
  have hpr := fun n => isProb_rsc hρ (n+1)
  obtain ⟨k₀, hk⟩ := partial_limit hr1 hs hL hρ (half_pos hε)
  filter_upwards [hk k₀ le_rfl] with n hn N G _ hG
  obtain ⟨i1, i2, e1, e2⟩ := hn N G hG
  have hG' : Integrable (Gmax G r L) (Measure.pi fun _ => rsc s ρ (n+1)) :=
    Integrable.of_bound (measurable_Gmax r L).aestronglyMeasurable (r * L * Fintype.card (Fin N))
      (ae_of_all _ fun W => by
        rw [Real.norm_of_nonneg (Gmax_nonneg r L W)]; exact Gmax_le r hL W)
  have hcmp : ∀ᵐ W ∂(Measure.pi fun _ : Sym2 (Fin N) => rsc s ρ (n+1)),
      ∑ e ∈ fac G W (msg G L r W (k₀+1) false), (2 * L - W e) ≤ Gmax G r L W ∧
      Gmax G r L W ≤ ∑ e ∈ fac G W (msg G L r W (k₀+1) false), (2 * L - W e)
        + cerr G L W (msg G L r W (k₀+1) false) (msg G L r W (k₀+1) true) := by
    filter_upwards [ae_pi_nonneg hρ (n+1)] with W hW
    have hB := bracket_msg (G := G) hr1 hL hW k₀
    have hg : ∀ M : Finset (Sym2 (Fin N)),
        ∑ e ∈ M, gainφ L (W e) = ∑ e ∈ M, (2 * L - W e) := fun M =>
      sum_congr rfl fun e _ => by unfold gainφ; rw [max_eq_left (hW e)]
    constructor
    · rw [← hg]
      exact le_sup' (fun M => ∑ e ∈ M, gainφ L (W e))
        (mem_pfac.2 ⟨fac_subset, deg_fac_le hB hr1⟩)
    · refine sup'_le _ _ fun M hM => ?_
      rw [hg]
      obtain ⟨h1, h2⟩ := mem_pfac.1 hM
      have := certificate hB hr1 hL hW h1 h2
      have h3 : 0 ≤ ∑ e ∈ symmDiff (fac G W (msg G L r W (k₀+1) false)) M,
          |slack G L r W (msg G L r W (k₀+1) false) e| := sum_nonneg fun _ _ => abs_nonneg _
      linarith
  have m1 := integral_mono_ae i1 hG' (hcmp.mono fun _ h => h.1)
  have m2 := integral_mono_ae hG' (i1.add i2) (hcmp.mono fun _ h => h.2)
  rw [integral_add' i1 i2] at m2
  rw [abs_le] at e1 ⊢
  constructor <;> linarith [e1.1, e1.2]

/-- **Concentration of the optimal gain.** -/
theorem Gmax_conc (hr1 : 1 ≤ r) (hs : 0 < s) (hL : 0 < L) {ρ : Measure ℝ}
    (hρ : IsCostLaw s ρ) {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n+1) →
      (Measure.pi fun _ => rsc s ρ (n+1)).real {W | (gLim r s L + ε) * N ≤ Gmax G r L W}
        ≤ Real.exp (-c * N) ∧
      (Measure.pi fun _ => rsc s ρ (n+1)).real {W | Gmax G r L W ≤ (gLim r s L - ε) * N}
        ≤ Real.exp (-c * N) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr1
  set C := (r:ℝ) * (2 * L) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨2 * (ε/2)^2 / C^2, by positivity, ?_⟩
  filter_upwards [Gmax_mean hr1 hs hL.le hρ (half_pos hε)] with n hn N G _ hG
  have := isProb_rsc hρ (n+1)
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    simp only [CharP.cast_eq_zero, mul_zero, Real.exp_zero]
    exact ⟨measureReal_le_one, measureReal_le_one⟩
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hm := abs_le.1 (hn N G hG)
  have hexp : -(2 * (ε/2 * N) ^ 2) / (N * C ^ 2) = -(2 * (ε/2)^2 / C^2) * N := by field_simp
  constructor
  · have h1 := mcdiarmid_edges hN (rsc s ρ (n+1)) (Gmax G r L) (measurable_Gmax r L) hC0
      (fun i w w' h => Gmax_lipschitz hL.le i w w' h) (a := ε/2 * N) (by positivity)
    rw [hexp] at h1
    refine (measureReal_mono fun W hW => ?_).trans h1
    rw [Set.mem_setOf_eq] at hW ⊢
    linarith [hm.2]
  · have h1 := mcdiarmid_edges hN (rsc s ρ (n+1)) (fun W => -Gmax G r L W)
      (measurable_Gmax r L).neg hC0
      (fun i w w' h => by
        rw [neg_sub_neg, abs_sub_comm]; exact Gmax_lipschitz hL.le i w w' h)
      (a := ε/2 * N) (by positivity)
    rw [hexp, integral_neg] at h1
    refine (measureReal_mono fun W hW => ?_).trans h1
    rw [Set.mem_setOf_eq] at hW ⊢
    linarith [hm.1]

/-! ## Large cutoffs -/

/-- `L r - gLim → β` as the cutoff tends to infinity. -/
theorem tendsto_gLim (hr1 : 1 ≤ r) (hs : 0 < s) {μ : Measure ℝ} (hμ : IsSolution r s μ) :
    Tendsto (fun L => L * r - gLim r s L) atTop (𝓝 (beta s μ)) := by
  have hprob := isProb_gam hr1
  obtain ⟨c₀, hc₀, hA⟩ := A_L_ge hr1 hs
  have h1 := (tendsto_double_U hr1 hs hμ (q := s + 1) (by linarith) le_rfl).const_mul
    (s / (2 * (s + 1)))
  -- the missing degree
  have h2 : Tendsto (fun L => L * (r * hr (r+1) (c₀ * L ^ s))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun y : ℝ => y ^ (1/s) * Real.exp (-(c₀/2) * y)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by positivity)
    have h3 := (hexp.comp (tendsto_rpow_atTop hs)).const_mul
      ((r:ℝ) * ((r+1 : ℕ) * 2 ^ (r+1)))
    rw [mul_zero] at h3
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [eventually_ge_atTop 0] with L hL
      have := hr_pos (r := r+1) (by omega) (show 0 ≤ c₀ * L ^ s by positivity)
      positivity
    · filter_upwards [eventually_ge_atTop 0] with L hL
      have h4 := hr_le_exp (r+1) (show 0 ≤ c₀ * L ^ s by positivity)
      simp only [Function.comp_apply]
      rw [← Real.rpow_mul hL, mul_one_div_cancel hs.ne', Real.rpow_one]
      calc L * (r * hr (r+1) (c₀ * L ^ s))
          ≤ L * (r * ((r+1 : ℕ) * 2 ^ (r+1) * Real.exp (-(c₀ * L ^ s / 2)))) := by gcongr
        _ = _ := by rw [show -(c₀ / 2) * L ^ s = -(c₀ * L ^ s / 2) by ring]; ring
  have hcomb : ∀ L : ℝ, 0 ≤ L → |L * r - gLim r s L - s / (2 * (s + 1))
      * ∫ x, ppow (s+1) (Ulim r s L x.1 + Ulim r s L x.2) ∂(gam r).prod (gam r)|
      ≤ L * (r * hr (r+1) (c₀ * L ^ s)) := by
    intro L hL
    have hg := good_U (r := r) hr1 hs hL
    have hi : ∀ q : ℝ, 0 < q → Integrable (fun x : ℝ × ℝ =>
        ppow q (Ulim r s L x.1 + Ulim r s L x.2)) ((gam r).prod (gam r)) := fun q hq =>
      Integrable.of_bound (((continuous_ppow hq).measurable.comp
        ((hg.meas.comp measurable_fst).add (hg.meas.comp measurable_snd))).aestronglyMeasurable)
        (ppow q (L + L)) (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (ppow_nonneg _ _)]
          exact ppow_mono hq (add_le_add (hg.hi _) (hg.hi _)))
    set I₁ := ∫ x, ppow s (Ulim r s L x.1 + Ulim r s L x.2) ∂(gam r).prod (gam r) with hI₁
    set I₂ := ∫ x, ppow (s+1) (Ulim r s L x.1 + Ulim r s L x.2) ∂(gam r).prod (gam r) with hI₂
    have e1 : gLim r s L = L * I₁ - s / (2 * (s+1)) * I₂ := by
      unfold gLim
      simp_rw [Phi_gain hs]
      rw [integral_sub ((hi s hs).const_mul _) ((hi (s+1) (by linarith)).const_mul _),
        integral_const_mul, integral_const_mul]
      field_simp; ring
    have e2 : I₁ = ∫ t, min t (Au r s (Ulim r s L) L) ∂gam r := by
      rw [hI₁, integral_prod _ (hi s hs)]
      exact integral_congr_ae (U_eq hr1 hs hL)
    set a := Au r s (Ulim r s L) L with ha
    have ha0 : 0 ≤ a := Au_nonneg _ _
    have e3 : (r:ℝ) - I₁ = ∫ t, max (t - a) 0 ∂gam r := by
      rw [e2, ← integral_id_gam hr1, ← integral_sub (integrable_id_gam hr1)
        (integrable_min hr1 a)]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      rcases le_total t a with h | h
      · simp only [min_eq_left h, sub_self]; rw [max_eq_right (by linarith)]
      · simp only [min_eq_right h]; rw [max_eq_left (by linarith)]
    have e4 : (r:ℝ) - I₁ ≤ r * hr (r+1) (c₀ * L ^ s) := by
      rw [e3]
      refine (integral_excess_gam hr1 ha0).trans ?_
      gcongr
      exact hr_anti (by omega) (by positivity) (hA L hL)
    have e5 : 0 ≤ (r:ℝ) - I₁ := by rw [e3]; exact integral_nonneg fun t => le_max_right _ _
    rw [e1, show L * r - (L * I₁ - s / (2 * (s+1)) * I₂) - s / (2 * (s+1)) * I₂
      = L * (r - I₁) by ring, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left e4 hL
  have h5 : Tendsto (fun L => L * r - gLim r s L - s / (2 * (s + 1))
      * ∫ x, ppow (s+1) (Ulim r s L x.1 + Ulim r s L x.2) ∂(gam r).prod (gam r)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop 0] with L hL
    rw [Real.norm_eq_abs]; exact hcomb L hL
  have h6 := h5.add h1
  rw [zero_add] at h6
  exact h6.congr fun L => by ring

theorem beta_pos (hr1 : 1 ≤ r) (hs : 0 < s) {μ : Measure ℝ} (hμ : IsSolution r s μ) :
    0 < beta s μ := by
  have hprob := isProb_gam hr1
  obtain ⟨u, hu, rfl, -, -, hsurj⟩ := hμ.exists_rep hr1 hs
  obtain ⟨K, hKm, hK1, hKi, hKd⟩ := exists_dom hr1 hs (p := s + 1) (by linarith)
  have hi := integrable_double hr1 (q := s + 1) (by linarith) le_rfl hK1 hKi hu.meas
    (hKd u hu.sub)
  unfold beta
  rw [double_map hr1 hu.meas (by linarith) hi]
  refine mul_pos (by positivity) ?_
  rw [integral_pos_iff_support_of_nonneg (fun x => ppow_nonneg _ _) hi]
  obtain ⟨T, hT, hT1⟩ := hsurj 1
  have hsub : Set.Ici T ×ˢ Set.Ici T ⊆ Function.support
      fun x : ℝ × ℝ => ppow (s+1) (u x.1 + u x.2) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have h1 := hu.mono hT (hT.trans_le hx) hx
    have h2 := hu.mono hT (hT.trans_le hy) hy
    exact (ppow_pos (by simp only; linarith)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.prod_prod]
  have h3 : 0 < gam r (Set.Ici T) := by
    have := gam_Ici hr1 hT.le
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [measureReal_def, h0] at this
    exact (hr_pos hr1 hT.le).ne this
  exact ENNReal.mul_pos h3.ne' h3.ne'

end Tours
