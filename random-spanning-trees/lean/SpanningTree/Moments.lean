module

public import SpanningTree.Variance
public import SpanningTree.Asymptotic

/-!
# `L^p` estimates
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal

namespace SpanningTree

/-- Tangent line of `x ↦ x^(k+1)` at `y`. -/
lemma tangent_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    ((k : ℝ) + 1) * y ^ k * x ≤ x ^ (k + 1) + k * y ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_right ih hx
    have h2 : 0 ≤ ((k : ℝ) + 1) * y ^ k * (x - y) ^ 2 := by positivity
    push_cast
    have e1 : (x ^ (k + 1) + k * y ^ (k + 1)) * x = x ^ (k + 1 + 1) + k * y ^ (k + 1) * x := by ring
    have e2 : ((k : ℝ) + 1) * y ^ k * (x - y) ^ 2
        = ((k : ℝ) + 1) * y ^ k * x * x - 2 * ((k : ℝ) + 1) * y ^ (k + 1) * x
          + ((k : ℝ) + 1) * y ^ (k + 1 + 1) := by ring
    nlinarith

/-- Jensen's inequality for a weight on an interval. -/
lemma jensen_weight {a b : ℝ} (hab : a ≤ b) {w f : ℝ → ℝ} (hw : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hf : ∀ t ∈ Icc a b, 0 ≤ f t) (hR : 0 < ∫ t in a..b, w t) (p : ℕ) (hp : 1 ≤ p)
    (i1 : IntervalIntegrable w volume a b) (i2 : IntervalIntegrable (fun t => w t * f t) volume a b)
    (i3 : IntervalIntegrable (fun t => w t * f t ^ p) volume a b) :
    (∫ t in a..b, w t * f t) ^ p
      ≤ (∫ t in a..b, w t) ^ (p - 1) * ∫ t in a..b, w t * f t ^ p := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  set R := ∫ t in a..b, w t with hRdef
  set I := ∫ t in a..b, w t * f t with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab fun t ht => mul_nonneg (hw t ht) (hf t ht)
  set y := I / R with hy
  have hy0 : 0 ≤ y := div_nonneg hI0 hR.le
  have h1 : ∫ t in a..b, ((k : ℝ) + 1) * y ^ k * (w t * f t)
      ≤ ∫ t in a..b, (w t * f t ^ (k + 1) + k * y ^ (k + 1) * w t) := by
    refine intervalIntegral.integral_mono_on hab (i2.const_mul _) (i3.add (i1.const_mul _))
      fun t ht => ?_
    have := mul_le_mul_of_nonneg_left (tangent_pow (hf t ht) hy0 k) (hw t ht)
    linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i3 (i1.const_mul _),
    intervalIntegral.integral_const_mul, ← hI, ← hRdef] at h1
  have hIy : I = y * R := by rw [hy]; field_simp
  have h2 : y ^ (k + 1) * R ≤ ∫ t in a..b, w t * f t ^ (k + 1) := by
    have e1 : ((k : ℝ) + 1) * y ^ k * I = (k : ℝ) * y ^ (k + 1) * R + y ^ (k + 1) * R := by
      rw [hIy]; ring
    rw [e1] at h1; linarith
  rw [Nat.add_sub_cancel]
  calc I ^ (k + 1) = R ^ k * (y ^ (k + 1) * R) := by rw [hIy]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

section
variable {E : Type*} [Fintype E]

/-- Exchange of integrals for an integrand that also depends on `t`. -/
lemma swap_lev {g : Finset E → ℝ → ℝ} (hg : ∀ S, Continuous (g S)) {a b : ℝ} (h0 : 0 ≤ a)
    (hab : a ≤ b) (h1 : b ≤ 1) :
    Integrable (fun c => ∫ t in a..b, g (lev c t) t) (unif E) ∧
    ∫ c, (∫ t in a..b, g (lev c t) t) ∂(unif E) = ∫ t in a..b, Ex t fun S => g S t := by
  have hm : Measurable fun q : (E → ℝ) × ℝ => g (lev q.1 q.2) q.2 := by
    have e1 : (fun q : (E → ℝ) × ℝ => g (lev q.1 q.2) q.2)
        = fun q => ∑ S : Finset E, (if lev q.1 q.2 = S then (1 : ℝ) else 0) * g S q.2 := by
      funext q; simp
    rw [e1]
    exact Finset.measurable_fun_sum _ fun S _ =>
      (measurable_lev fun T => if T = S then (1 : ℝ) else 0).mul
        ((hg S).measurable.comp measurable_snd)
  have hB : ∃ C, ∀ S, ∀ t ∈ Icc a b, ‖g S t‖ ≤ C := by
    have h2 : ∀ S, ∃ C, ∀ t ∈ Icc a b, ‖g S t‖ ≤ C := fun S =>
      isCompact_Icc.exists_bound_of_continuousOn (hg S).continuousOn
    choose C hC using h2
    refine ⟨∑ S, |C S|, fun S t ht => (hC S t ht).trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun S => |C S|) (fun _ _ => abs_nonneg _) (Finset.mem_univ S)
  obtain ⟨C, hC⟩ := hB
  have hint : Integrable (fun q : (E → ℝ) × ℝ => g (lev q.1 q.2) q.2)
      ((unif E).prod (volume.restrict (Ioc a b))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    have : ∀ᵐ q ∂((unif E).prod (volume.restrict (Ioc a b))), q.2 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [this] with q hq
    exact hC _ _ ⟨hq.1.le, hq.2⟩
  simp_rw [intervalIntegral.integral_of_le hab]
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  exact integral_lev (fun S => g S t) (h0.trans ht.1.le) (ht.2.trans h1)

/-- Pointwise integrability in the level. -/
lemma ii_lev {g : Finset E → ℝ → ℝ} (hg : ∀ S, Continuous (g S)) (c : E → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t => g (lev c t) t) volume a b := by
  have e1 : (fun t => g (lev c t) t)
      = fun t => ∑ S : Finset E, (if lev c t = S then (1 : ℝ) else 0) * g S t := by
    funext t; simp
  rw [e1]
  have h2 : ∀ S : Finset E, IntervalIntegrable
      (fun t => (if lev c t = S then (1 : ℝ) else 0) * g S t) volume a b := by
    intro S
    have hm : Measurable fun t => if lev c t = S then (1 : ℝ) else 0 :=
      (measurable_lev fun T => if T = S then (1 : ℝ) else 0).comp
        (measurable_const.prodMk measurable_id)
    have h3 : IntervalIntegrable (fun t => if lev c t = S then (1 : ℝ) else 0) volume a b := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      dsimp only; split_ifs <;> simp
    exact h3.mul_continuousOn (hg S).continuousOn
  simpa [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun S _ => h2 S

/-- From a moment bound to the `L^p` norm. -/
lemma eLpNorm_le_of_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ} (hp : 1 ≤ p)
    {f : Ω → ℝ} {C : ℝ} (hfm : AEStronglyMeasurable f μ) (hC : 0 ≤ C) (hf : ∀ ω, 0 ≤ f ω)
    (hi : Integrable (fun ω => f ω ^ p) μ) (h : ∫ ω, f ω ^ p ∂μ ≤ C ^ p) :
    eLpNorm f p μ ≤ ENNReal.ofReal C := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 (ENNReal.natCast_ne_top p) hfm]
  rw [ENNReal.toReal_natCast]
  have h1 : ∀ ω, ‖f ω‖ₑ ^ (p : ℝ) = ENNReal.ofReal (f ω ^ p) := by
    intro ω
    rw [ENNReal.rpow_natCast, Real.enorm_eq_ofReal (hf ω), ENNReal.ofReal_pow (hf ω)]
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => pow_nonneg (hf ω) p)]
  calc (ENNReal.ofReal (∫ ω, f ω ^ p ∂μ)) ^ (1 / (p : ℝ))
      ≤ (ENNReal.ofReal (C ^ p)) ^ (1 / (p : ℝ)) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by positivity)
    _ = ENNReal.ofReal C := by
        rw [ENNReal.ofReal_pow hC, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        rw [mul_one_div_cancel hpr.ne', ENNReal.rpow_one]

end

namespace MGraph
variable {V E : Type*} [Fintype V] [Fintype E] {M : MGraph V E}

/-- Fluctuation of the truncated cost. -/
lemma fluct_moment [Nonempty V] {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    eLpNorm (fun c => ∫ t in (0 : ℝ)..u,
        |(M.cc (lev c t) : ℝ) - Ex t fun S => (M.cc S : ℝ)|) p (unif E)
      ≤ ENNReal.ofReal (u * (Fintype.card V * (Fintype.card V : ℝ) ^ (-(1 / p : ℝ)))) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hpr : (0 : ℝ) < p := by positivity
  let g : Finset E → ℝ → ℝ := fun S t => |(M.cc S : ℝ) - Ex t fun S => (M.cc S : ℝ)|
  have hg : ∀ S, Continuous (g S) := fun S => (continuous_const.sub (continuous_Ex _)).abs
  have hgp : ∀ S, Continuous (fun t => g S t ^ p) := fun S => (hg S).pow p
  have hpt : ∀ c, (∫ t in (0 : ℝ)..u, g (lev c t) t) ^ p
      ≤ u ^ (p - 1) * ∫ t in (0 : ℝ)..u, g (lev c t) t ^ p := by
    intro c
    rcases hu.eq_or_lt with h | h
    · rw [← h]; simp [show p ≠ 0 by omega]
    · have := jensen_weight hu (w := fun _ => 1) (f := fun t => g (lev c t) t)
        (fun _ _ => zero_le_one) (fun t _ => abs_nonneg _) (by simpa using h) p (by omega)
        intervalIntegrable_const (by simpa using ii_lev hg c 0 u)
        (by simpa using ii_lev hgp c 0 u)
      simpa using this
  obtain ⟨i1, e1⟩ := swap_lev hgp le_rfl hu hu1
  obtain ⟨i0, _⟩ := swap_lev hg le_rfl hu hu1
  have hnn : ∀ c, 0 ≤ ∫ t in (0 : ℝ)..u, g (lev c t) t := fun c =>
    intervalIntegral.integral_nonneg hu fun t _ => abs_nonneg _
  have hip : Integrable (fun c => (∫ t in (0 : ℝ)..u, g (lev c t) t) ^ p) (unif E) := by
    refine Integrable.mono' (i1.const_mul (u ^ (p - 1))) (i0.aestronglyMeasurable.pow p)
      (ae_of_all _ fun c => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hnn c) p)]
    exact hpt c
  refine eLpNorm_le_of_moment (by omega) i0.aestronglyMeasurable (by positivity) hnn hip ?_
  refine (integral_mono hip (i1.const_mul _) hpt).trans ?_
  rw [integral_const_mul, e1]
  have h2 : ∫ t in (0 : ℝ)..u, Ex t (fun S => g S t ^ p) ≤ ∫ _t in (0 : ℝ)..u, n ^ (p - 1) := by
    have hc : Continuous fun t => Ex t (fun S => g S t ^ p) := by
      unfold Ex wt
      refine continuous_finsetSum _ fun S _ => Continuous.mul ?_ (hgp S)
      refine continuous_finsetProd _ fun e _ => ?_
      split_ifs
      · exact continuous_id
      · exact continuous_const.sub continuous_id
    refine intervalIntegral.integral_mono_on hu (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun t ht => ?_
    exact moment_cc ht.1 (ht.2.trans hu1) hp
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  have h3 : (n ^ (-(1 / p : ℝ))) ^ p = n⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    rw [show -(1 / (p : ℝ)) * p = -1 by field_simp, Real.rpow_neg_one]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  rw [mul_pow, mul_pow, h3, Nat.add_sub_cancel]
  field_simp
  ring

/-- Junctions inside the blocks. -/
lemma pieces_Lp [Nonempty V] {K : ℕ} (hK : 1 ≤ K) {r : Setoid V} (hr : M.Tight K r) {p : ℕ}
    (hp : 1 ≤ p) {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) {Q : ℝ} (hQ : 0 ≤ Q)
    (hm : Ex u (fun S => (M.pieces r S : ℝ) ^ p) ≤ Q ^ p) :
    eLpNorm (fun c => ∫ t in u..1, (M.pieces r (lev c t) : ℝ)) p (unif E)
      ≤ ENNReal.ofReal (2 * p / K * Q) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  set a : ℝ := K / (2 * p) with ha
  have ha0 : 0 < a := by positivity
  let w : ℝ → ℝ := fun t => Real.exp (-(a * (t - u)))
  have hw : Continuous w := by fun_prop
  let D : Finset E → ℝ := fun S => (M.pieces r S : ℝ)
  let g : Finset E → ℝ → ℝ := fun S t => w t * (D S * Real.exp (a * (t - u))) ^ p
  have hg : ∀ S, Continuous (g S) := fun S => by fun_prop
  have hD : ∀ S, Continuous (fun _ : ℝ => D S) := fun S => continuous_const
  have hwD : ∀ S t, w t * (D S * Real.exp (a * (t - u))) = D S := by
    intro S t
    simp only [w]
    rw [mul_left_comm, ← Real.exp_add]; simp
  set R := ∫ t in u..1, w t with hR
  have hR0 : 0 < R := intervalIntegral.intervalIntegral_pos_of_pos
    (hw.intervalIntegrable _ _) (fun t => Real.exp_pos _) hu1
  have hR1 : R ≤ 1 / a := integral_exp_le ha0 hu1.le
  have hpt : ∀ c, (∫ t in u..1, D (lev c t)) ^ p ≤ R ^ (p - 1) * ∫ t in u..1, g (lev c t) t := by
    intro c
    have := jensen_weight hu1.le (w := w) (f := fun t => D (lev c t) * Real.exp (a * (t - u)))
      (fun t _ => (Real.exp_pos _).le) (fun t _ => by positivity) hR0 p hp
      (hw.intervalIntegrable _ _) (by simp_rw [hwD]; exact ii_lev hD c u 1) (ii_lev hg c u 1)
    simp_rw [hwD] at this
    exact this
  obtain ⟨i1, e1⟩ := swap_lev hg hu hu1.le le_rfl
  obtain ⟨i0, _⟩ := swap_lev hD hu hu1.le le_rfl
  have hnn : ∀ c, 0 ≤ ∫ t in u..1, D (lev c t) := fun c =>
    intervalIntegral.integral_nonneg hu1.le fun t _ => Nat.cast_nonneg _
  have hip : Integrable (fun c => (∫ t in u..1, D (lev c t)) ^ p) (unif E) := by
    refine Integrable.mono' (i1.const_mul (R ^ (p - 1))) (i0.aestronglyMeasurable.pow p)
      (ae_of_all _ fun c => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hnn c) p)]
    exact hpt c
  refine eLpNorm_le_of_moment hp i0.aestronglyMeasurable (by positivity) hnn hip ?_
  refine (integral_mono hip (i1.const_mul _) hpt).trans ?_
  rw [integral_const_mul, e1]
  have h2 : ∀ t ∈ Icc u 1, Ex t (fun S => g S t) ≤ w t * Q ^ p := by
    intro t ht
    have a1 : (fun S => g S t) = fun S => (w t * Real.exp (a * (t - u)) ^ p) * D S ^ p := by
      funext S; simp only [g]; rw [mul_pow]; ring
    rw [a1, Ex_mul]
    have a2 := pieces_decay hr hp hu ht.1 ht.2
    have a3 : Real.exp (a * (t - u)) ^ p * Real.exp (-((K : ℝ) / 2 * (t - u))) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have : (p : ℝ) * (a * (t - u)) + -((K : ℝ) / 2 * (t - u)) = 0 := by rw [ha]; field_simp; ring
      rw [this, Real.exp_zero]
    calc w t * Real.exp (a * (t - u)) ^ p * Ex t (fun S => D S ^ p)
        ≤ w t * Real.exp (a * (t - u)) ^ p * (Real.exp (-((K : ℝ) / 2 * (t - u)))
            * Ex u (fun S => D S ^ p)) := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = w t * (Real.exp (a * (t - u)) ^ p * Real.exp (-((K : ℝ) / 2 * (t - u))))
            * Ex u (fun S => D S ^ p) := by ring
      _ = w t * Ex u (fun S => D S ^ p) := by rw [a3, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
  have h3 : ∫ t in u..1, Ex t (fun S => g S t) ≤ R * Q ^ p := by
    have hc : Continuous fun t => Ex t (fun S => g S t) := by
      unfold Ex wt
      refine continuous_finsetSum _ fun S _ => Continuous.mul ?_ (hg S)
      refine continuous_finsetProd _ fun e _ => ?_
      split_ifs
      · exact continuous_id
      · exact continuous_const.sub continuous_id
    refine (intervalIntegral.integral_mono_on hu1.le (hc.intervalIntegrable _ _)
      ((hw.mul continuous_const).intervalIntegrable _ _) h2).trans (le_of_eq ?_)
    exact intervalIntegral.integral_mul_const _ _
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  calc R ^ k * ∫ t in u..1, Ex t (fun S => g S t) ≤ R ^ k * (R * Q ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = R ^ (k + 1) * Q ^ (k + 1) := by ring
    _ ≤ (1 / a) ^ (k + 1) * Q ^ (k + 1) := by gcongr
    _ = _ := by rw [← mul_pow, ha, one_div_div]

end MGraph
end SpanningTree
