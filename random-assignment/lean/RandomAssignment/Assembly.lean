module

public import RandomAssignment.Basic
public import RandomAssignment.Comparison

/-!
# Concentration and convergence in `L^p`

Concentration of the cost with penalties and of the value of a local rule, and the passage from concentration and
bounded moments to convergence in `L^p`. The theorem is assembled in `LocalRule/Final.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal

namespace RandomAssignment

variable {n : ℕ}

lemma card_edges {d : ℕ} {E : Finset (Fin n × Fin n)} (hE : IsRegular d E) :
    (E.card : ℝ) = n * d := by
  have := sum_edges_left hE fun _ => (1:ℝ)
  simpa [mul_comm] using this

lemma frac_le_one {E : Finset (Fin n × Fin n)} {m : Fin n × Fin n → ℝ}
    (hm : IsFracMatching E m) (e : Fin n × Fin n) : m e ≤ 1 :=
  (single_le_sum (f := fun j => m (e.1, j)) (fun _ _ => hm.nonneg _) (mem_univ e.2)).trans
    (hm.row e.1)

/-! ## Concentration of `C_λ` -/

/-- `C_λ` with negative costs replaced by zero (they have probability zero). -/
noncomputable def penPos (lam : ℝ) (d : ℕ) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℝ) : ℝ :=
  penCost lam d E fun e => max (w e) 0

lemma penPos_ae (lam : ℝ) (d : ℕ) (E : Finset (Fin n × Fin n)) :
    penPos lam d E =ᵐ[costLaw n] penCost lam d E := by
  filter_upwards [ae_nonneg_cost n] with w hw
  unfold penPos
  congr 1
  funext e
  exact max_eq_left (hw e)

lemma measurable_penPos (lam : ℝ) (d : ℕ) (E : Finset (Fin n × Fin n)) :
    Measurable (penPos lam d E) := by
  have h : Measurable fun (w : Fin n × Fin n → ℝ) (e : Fin n × Fin n) => max (w e) 0 := by
    fun_prop
  exact (measurable_penCost lam d E).comp h

lemma penPos_le_add {lam : ℝ} (hlam : 0 ≤ lam) (d : ℕ) (E : Finset (Fin n × Fin n))
    (i : Fin n) (w w' : Fin n × Fin n → ℝ) (h : ∀ e, e.1 ≠ i → w e = w' e) :
    penPos lam d E w ≤ penPos lam d E w' + lam := by
  unfold penPos penCost
  rw [← sub_le_iff_le_add]
  refine Finset.le_inf' _ _ fun M hM => ?_
  rw [sub_le_iff_le_add]
  have hM' := mem_filter.1 hM
  set M' := M.filter fun e => e.1 ≠ i with hM'def
  have hsub : M' ⊆ M := filter_subset _ _
  have hmem : M' ∈ matchings E := by
    refine mem_filter.2 ⟨mem_powerset.2 (hsub.trans (mem_powerset.1 hM'.1)), ?_⟩
    exact fun a ha b hb => hM'.2 a (hsub ha) b (hsub hb)
  refine (Finset.inf'_le _ hmem).trans ?_
  have hcard : M.card ≤ M'.card + 1 := by
    have h1 := card_filter_add_card_filter_not (s := M) (fun e => e.1 ≠ i)
    have h2 : (M.filter fun e => ¬ e.1 ≠ i).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      rw [mem_filter, not_not] at ha hb
      exact (hM'.2 a ha.1 b hb.1).1 (ha.2.trans hb.2.symm)
    rw [← hM'def] at h1
    omega
  have hsum : ∑ e ∈ M', (d:ℝ) * max (w e) 0 ≤ ∑ e ∈ M, (d:ℝ) * max (w' e) 0 := by
    have : ∑ e ∈ M', (d:ℝ) * max (w e) 0 = ∑ e ∈ M', (d:ℝ) * max (w' e) 0 :=
      sum_congr rfl fun e he => by rw [h e (mem_filter.1 he).2]
    rw [this]
    exact sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
      mul_nonneg (Nat.cast_nonneg d) (le_max_right _ _)
  have : lam * ((n:ℝ) - M'.card) ≤ lam * ((n:ℝ) - M.card) + lam := by
    have hc : (M.card : ℝ) ≤ M'.card + 1 := by exact_mod_cast hcard
    have := mul_le_mul_of_nonneg_left hc hlam
    linarith
  linarith

lemma penPos_concentration {lam : ℝ} (hlam : 0 < lam) (d : ℕ) (E : Finset (Fin n × Fin n))
    (hn : 0 < n) (s : ℝ) (hs : s = 1 ∨ s = -1) (u : ℝ) (hu : 0 ≤ u) :
    (costLaw n).real {w | u * n ≤ s * (penPos lam d E w - ∫ y, penPos lam d E y ∂costLaw n)}
      ≤ Real.exp (-(2 * u ^ 2 / lam ^ 2) * n) := by
  have h := mcdiarmid_rows hn (fun w => s * penPos lam d E w)
    ((measurable_penPos lam d E).const_mul s) lam hlam (fun i w w' hww => ?_) (u * n)
    (by positivity)
  · rw [integral_const_mul] at h
    simp_rw [← mul_sub] at h
    refine h.trans_eq ?_
    have hn' : (n:ℝ) ≠ 0 := by positivity
    congr 1
    field_simp
  · have h1 := penPos_le_add hlam.le d E i w w' hww
    have h2 := penPos_le_add hlam.le d E i w' w fun e he => (hww e he).symm
    have h3 : |penPos lam d E w - penPos lam d E w'| ≤ lam :=
      abs_le.2 ⟨by linarith, by linarith⟩
    rw [← mul_sub, abs_mul]
    rcases hs with rfl | rfl <;> simpa using h3

/-! ## Concentration of the value of the local rule -/

/-- `penValue` for nonnegative costs, written with bounded summands. -/
noncomputable def valClamp (lam : ℝ) (d : ℕ) (m : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ)
    (w : Fin n × Fin n → ℝ) : ℝ :=
  lam * n - ∑ e, min lam (max (lam - d * w e) 0) * m w e

lemma valClamp_eq {lam Δ : ℝ} {d : ℕ} {E : Finset (Fin n × Fin n)}
    {m : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ} (hm : IsRule lam Δ d E m)
    {w : Fin n × Fin n → ℝ} (hw : ∀ e, 0 ≤ w e) :
    valClamp lam d m w = penValue lam d w (m w) := by
  have : ∀ e, min lam (max (lam - d * w e) 0) * m w e
      = lam * m w e - d * w e * m w e := by
    intro e
    by_cases h : m w e = 0
    · simp [h]
    have h1 := hm.isOpen w e h
    have h2 : 0 ≤ (d:ℝ) * w e := mul_nonneg (Nat.cast_nonneg d) (hw e)
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  unfold valClamp penValue
  rw [sum_congr rfl fun e _ => this e, sum_sub_distrib, ← mul_sum]
  ring

lemma valClamp_le_add {lam Δ : ℝ} (hlam : 0 ≤ lam) {d : ℕ} {E : Finset (Fin n × Fin n)}
    {m : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ} (hm : IsRule lam Δ d E m)
    (i : Fin n) (w w' : Fin n × Fin n → ℝ) (h : ∀ e, e.1 ≠ i → w e = w' e) :
    |valClamp lam d m w - valClamp lam d m w'| ≤ lam * (Δ + 1) := by
  set g : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ :=
    fun v e => min lam (max (lam - d * v e) 0) with hg
  have hg0 : ∀ v e, 0 ≤ g v e := fun v e => le_min hlam (le_max_right _ _)
  have hg1 : ∀ v e, g v e ≤ lam := fun v e => min_le_left _ _
  have key : valClamp lam d m w - valClamp lam d m w'
      = ∑ e, g w' e * (m w' e - m w e) + ∑ e, (g w' e - g w e) * m w e := by
    unfold valClamp
    rw [← sum_add_distrib, sub_sub_sub_cancel_left, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by simp only [hg]; ring
  have h1 : |∑ e, g w' e * (m w' e - m w e)| ≤ lam * Δ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ e, |g w' e * (m w' e - m w e)| ≤ lam * |m w e - m w' e| := by
      intro e
      rw [abs_mul, abs_of_nonneg (hg0 _ _), abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hg1 _ _) (abs_nonneg _)
    refine (sum_le_sum fun e _ => this e).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hm.stable i w w' h) hlam
  have h2 : |∑ e, (g w' e - g w e) * m w e| ≤ lam := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ e : Fin n × Fin n, |(g w' e - g w e) * m w e|
        ≤ if e.1 = i then lam * m w e else 0 := by
      intro e
      split_ifs with he
      · rw [abs_mul, abs_of_nonneg ((hm.matching w).nonneg e)]
        refine mul_le_mul_of_nonneg_right ?_ ((hm.matching w).nonneg e)
        exact abs_le.2 ⟨by linarith [hg0 w' e, hg1 w e], by linarith [hg1 w' e, hg0 w e]⟩
      · have : g w' e = g w e := by simp only [hg, h e he]
        rw [this, sub_self, zero_mul, abs_zero]
    refine (sum_le_sum fun e _ => this e).trans ?_
    rw [Fintype.sum_prod_type]
    have : ∀ a : Fin n, (∑ b, if (a, b).1 = i then lam * m w (a, b) else 0)
        = if a = i then lam * ∑ b, m w (a, b) else 0 := by
      intro a
      split_ifs with ha
      · rw [mul_sum]
      · simp
    rw [sum_congr rfl fun a _ => this a, sum_ite_eq' univ i, if_pos (mem_univ i)]
    exact (mul_le_mul_of_nonneg_left ((hm.matching w).row i) hlam).trans_eq (mul_one _)
  rw [key]
  refine (abs_add_le _ _).trans ?_
  linarith

lemma measurable_valClamp {lam Δ : ℝ} {d : ℕ} {E : Finset (Fin n × Fin n)}
    {m : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ} (hm : IsRule lam Δ d E m) :
    Measurable (valClamp lam d m) := by
  have h : ∀ e, Measurable fun w => m w e := fun e => (measurable_pi_apply e).comp hm.measurable
  unfold valClamp
  fun_prop

lemma valClamp_concentration {lam Δ : ℝ} (hlam : 0 < lam) (hΔ : 0 ≤ Δ) {d : ℕ}
    {E : Finset (Fin n × Fin n)} {m : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ}
    (hm : IsRule lam Δ d E m) (hn : 0 < n) (u : ℝ) (hu : 0 ≤ u) :
    (costLaw n).real {w | u * n ≤ valClamp lam d m w - ∫ y, valClamp lam d m y ∂costLaw n}
      ≤ Real.exp (-(2 * u ^ 2 / (lam * (Δ + 1)) ^ 2) * n) := by
  have h := mcdiarmid_rows hn _ (measurable_valClamp hm) (lam * (Δ + 1)) (by positivity)
    (fun i w w' hww => valClamp_le_add hlam.le hm i w w' hww) (u * n) (by positivity)
  refine h.trans_eq ?_
  have hn' : (n:ℝ) ≠ 0 := by positivity
  congr 1
  field_simp

/-! ## Concentration of `C_∞` -/

lemma real_union_five {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S A B C D F : Set Ω} (h : S ⊆ A ∪ B ∪ C ∪ D ∪ F) :
    μ.real S ≤ μ.real A + μ.real B + μ.real C + μ.real D + μ.real F := by
  refine (measureReal_mono h).trans ?_
  refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
  exact measureReal_union_le _ _

/-! ## `L^p` convergence and the constant -/

/-- Concentration and bounded moments give convergence in `L^p`. -/
lemma lp_of_concentration (hmom : MomentStatement) (γ : ℝ)
    (hconc : ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (n d : ℕ)
      (E : Finset (Fin n × Fin n)), d₀ ≤ d → d ≤ n → IsRegular d E →
        (costLaw n).real {w | ε < |(d:ℝ) * minCost E w / n - γ|} ≤ Real.exp (-c * n))
    (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ (n d : ℕ) (E : Finset (Fin n × Fin n)), d₀ ≤ d → d ≤ n → IsRegular d E →
      eLpNorm (fun w => (d:ℝ) * minCost E w / n - γ) p (costLaw n) ≤ ENNReal.ofReal ε := by
  set k := ⌈p.toReal⌉₊ + 1 with hk
  set q := 2 * k with hq
  have hq0 : q ≠ 0 := by omega
  have hpq : p < (q : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have := Nat.le_ceil p.toReal
    have : (⌈p.toReal⌉₊ : ℝ) < q := by
      exact_mod_cast (show ⌈p.toReal⌉₊ < q by omega)
    linarith
  obtain ⟨M, hM⟩ := hmom q
  set M' : ℝ := 2 ^ q * (max M 0 + |γ| ^ q) with hM'
  set R : ℝ := M' + 1 with hR
  have hM'0 : 0 ≤ M' := by positivity
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨d₁, c, hc, hcon⟩ := hconc (ε/2) (by positivity)
  set s : ℝ := 1 / p.toReal - 1 / (q:ℝ) with hs
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (by
    intro h; rw [h] at hp1; simp at hp1) hp
  have hs0 : 0 < s := by
    have hlt : p.toReal < q := by
      have := (ENNReal.toReal_lt_toReal hp (ENNReal.natCast_ne_top q)).2 hpq
      simpa using this
    have := one_div_lt_one_div_of_lt hp0 hlt
    rw [hs]; linarith
  set d₂ := ⌈Real.log (2 * R / ε) / (c * s)⌉₊
  refine ⟨d₁ + d₂ + 1, fun n d E hd hdn hE => ?_⟩
  have hd0 : 0 < d := by omega
  have hn : 0 < n := hd0.trans_le hdn
  set X : (Fin n × Fin n → ℝ) → ℝ := fun w => (d:ℝ) * minCost E w / n - γ with hX
  have hXm : Measurable X :=
    (((measurable_minCost E).const_mul _).div_const _).sub measurable_const
  set S := {w | ε/2 < |X w|}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hXm.abs
  have hY : MemLp (fun w => (d:ℝ) * minCost E w / n) q (costLaw n) := by
    have := (memLp_minCost (n := n) E q hq0).const_mul ((d:ℝ) / n)
    refine this.congr_norm ?_ (ae_of_all _ fun w => ?_)
    · exact (((measurable_minCost E).const_mul _).div_const _).aestronglyMeasurable
    · congr 1; ring
  have hXq : MemLp X q (costLaw n) := hY.sub (memLp_const γ)
  have hint : ∫ w, ‖X w‖ ^ q ∂costLaw n ≤ M' := by
    have hYq : Integrable (fun w => ((d:ℝ) * minCost E w / n) ^ q) (costLaw n) := by
      have := hY.integrable_norm_pow hq0
      refine this.congr (ae_of_all _ fun w => ?_)
      change ‖(d:ℝ) * minCost E w / n‖ ^ q = _
      rw [Real.norm_eq_abs, hq, pow_mul, sq_abs, ← pow_mul]
    have hb : ∀ w, ‖X w‖ ^ q ≤ 2 ^ q * (((d:ℝ) * minCost E w / n) ^ q + |γ| ^ q) := by
      intro w
      set y := (d:ℝ) * minCost E w / n with hy
      have h1 : ‖X w‖ ≤ 2 * max |y| |γ| := by
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        rw [two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 q).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 : |y| ^ q = y ^ q := by rw [hq, pow_mul, sq_abs, ← pow_mul]
      rcases max_cases |y| |γ| with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rw [h2]; exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (h2 ▸ by positivity)
    refine (integral_mono (hXq.integrable_norm_pow hq0)
      ((hYq.add (integrable_const _)).const_mul _) hb).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hYq (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add ((hM n d E hd0 hdn hE).trans (le_max_left _ _)) le_rfl) (by positivity)
  have hnormq : eLpNorm X q (costLaw n) ≤ ENNReal.ofReal R := by
    rw [hXq.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hq0) (ENNReal.natCast_ne_top q)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    have h0 : 0 ≤ ∫ w, ‖X w‖ ^ q ∂costLaw n := integral_nonneg fun _ => by positivity
    calc (∫ w, ‖X w‖ ^ q ∂costLaw n) ^ (q:ℝ)⁻¹ ≤ R ^ (q:ℝ)⁻¹ :=
          Real.rpow_le_rpow h0 (hint.trans (by linarith)) (by positivity)
      _ ≤ R ^ (1:ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hR1 (inv_le_one_of_one_le₀ ?_)
          exact_mod_cast Nat.one_le_iff_ne_zero.2 hq0
      _ = R := Real.rpow_one R
  -- split according to the size of `X`
  have hbig : eLpNorm (S.indicator X) p (costLaw n) ≤ ENNReal.ofReal (ε/2) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hSm.nullMeasurableSet]
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (costLaw n).restrict S)
      hpq.le hXm.aestronglyMeasurable
    rw [Measure.restrict_apply_univ, ENNReal.toReal_natCast] at h1
    refine h1.trans ?_
    have h2 : eLpNorm X q ((costLaw n).restrict S) ≤ ENNReal.ofReal R :=
      (eLpNorm_mono_measure X Measure.restrict_le_self).trans hnormq
    have h3 : costLaw n S ≤ ENNReal.ofReal (Real.exp (-c * n)) := by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hcon n d E (by omega) hdn hE)
    refine (mul_le_mul' h2 (ENNReal.rpow_le_rpow h3 hs0.le)).trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_mul]
    have h4 : Real.log (2 * R / ε) ≤ c * s * n := by
      have h5 : Real.log (2 * R / ε) / (c * s) ≤ n :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show d₂ ≤ n by omega))
      rw [div_le_iff₀ (by positivity)] at h5
      linarith
    have h6 : 2 * R / ε ≤ Real.exp (c * s * n) := by
      calc 2 * R / ε = Real.exp (Real.log (2 * R / ε)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.2 h4
    have h7 : R * Real.exp (-c * n * s) = R / Real.exp (c * s * n) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
    rw [h7, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hε] at h6
    linarith
  have hsmall : eLpNorm (Sᶜ.indicator X) p (costLaw n) ≤ ENNReal.ofReal (ε/2) := by
    have h1 : ∀ w, ‖Sᶜ.indicator X w‖ ≤ ε/2 := by
      intro w
      by_cases hw : w ∈ Sᶜ
      · rw [Set.indicator_of_mem hw]; exact not_lt.1 hw
      · rw [Set.indicator_of_notMem hw, norm_zero]; positivity
    refine (eLpNorm_le_of_ae_bound (hXm.indicator hSm.compl).aestronglyMeasurable
      (ae_of_all _ h1)).trans_eq ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
  have hsplit : X = S.indicator X + Sᶜ.indicator X := (Set.indicator_self_add_compl S X).symm
  calc eLpNorm X p (costLaw n) = eLpNorm (S.indicator X + Sᶜ.indicator X) p (costLaw n) := by
        rw [← hsplit]
    _ ≤ eLpNorm (S.indicator X) p (costLaw n) + eLpNorm (Sᶜ.indicator X) p (costLaw n) :=
        eLpNorm_add_le hp1
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := add_le_add hbig hsmall
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end RandomAssignment
