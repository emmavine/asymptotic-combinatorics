module

public import RibbonTilings.Lower

/-!
# Limits

`U n - log n → 1 - log π` is proved here. The limits of `τ_n - log₂ n` and `μ_n - log₂ n` are
derived here from two intermediate statements, which appear as
explicit hypotheses:

* `ManyHistories` (enough legal histories), proved later in `Estimates.lean`;
* `ClosingLemma` (from bands to rectangles), proved later in `ClosingProof.lean`.
-/

@[expose] public section

open scoped Real Topology
open Filter MeasureTheory

namespace RibbonTilings

theorem tendsto_U_sub_log :
    Tendsto (fun n : ℕ => U n - Real.log n) atTop (𝓝 (1 - Real.log π)) := by
  have bounds : ∀ n : ℕ, 0 < n → ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      2 * y ≤ 2 * n * Real.sin (π * y / (2 * n)) ∧ 2 * n * Real.sin (π * y / (2 * n)) ≤ π * y := by
    intro n hn y hy
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hx0 : 0 ≤ π * y / (2 * n) :=
      div_nonneg (mul_nonneg Real.pi_pos.le hy.1.le) (by positivity)
    have hx1 : π * y / (2 * n) ≤ π / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have : y ≤ n := le_trans hy.2 hn'
      nlinarith [Real.pi_pos]
    constructor
    · have h := Real.mul_le_sin hx0 hx1
      have e : 2 / π * (π * y / (2 * n)) = y / n := by
        have := Real.pi_ne_zero
        field_simp
      rw [e, div_le_iff₀ (by positivity)] at h
      nlinarith
    · have h := Real.sin_le hx0
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
  set G : ℕ → ℝ → ℝ := fun n y => Real.log (2 * n * Real.sin (π * y / (2 * n))) with hG
  have lim : Tendsto (fun n => ∫ y in (0 : ℝ)..1, G n y) atTop
      (𝓝 (∫ y in (0 : ℝ)..1, Real.log (π * y))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun y => |Real.log (2 * y)| + |Real.log (π * y)|) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n =>
        (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with n hn
      refine ae_of_all _ fun y hy => ?_
      rw [Set.uIoc_of_le zero_le_one] at hy
      obtain ⟨h1, h2⟩ := bounds n hn y hy
      have y0 := hy.1
      have a : Real.log (2 * y) ≤ G n y := Real.log_le_log (by positivity) h1
      have b : G n y ≤ Real.log (π * y) :=
        Real.log_le_log (lt_of_lt_of_le (by positivity) h1) h2
      rw [Real.norm_eq_abs, abs_le]
      have c1 := neg_abs_le (Real.log (2 * y))
      have c2 := le_abs_self (Real.log (π * y))
      have c3 := abs_nonneg (Real.log (2 * y))
      have c4 := abs_nonneg (Real.log (π * y))
      constructor <;> linarith
    · have h : ∀ k : ℝ, k ≠ 0 →
          IntervalIntegrable (fun y => |Real.log (k * y)|) volume 0 1 := by
        intro k hk
        refine IntervalIntegrable.abs ?_
        refine MeromorphicOn.intervalIntegrable_log (f := fun y => k * y) (fun x _ => ?_)
        exact (analyticAt_const.mul analyticAt_id).meromorphicAt
      exact (h 2 two_ne_zero).add (h π Real.pi_ne_zero)
    · refine ae_of_all _ fun y hy => ?_
      rw [Set.uIoc_of_le zero_le_one] at hy
      have y0 := hy.1
      refine (Real.continuousAt_log (by positivity)).tendsto.comp ?_
      have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simp only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] at h
      have x0 : Tendsto (fun n : ℕ => π * y / (2 * n)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
        · filter_upwards [eventually_gt_atTop 0] with n hn
          have : (0 : ℝ) < n := by exact_mod_cast hn
          have := Real.pi_pos
          exact (show 0 < π * y / (2 * n) by positivity).ne'
      have h2 := (h.comp x0).const_mul (π * y)
      rw [mul_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have := Real.pi_ne_zero
      have := y0.ne'
      simp only [Function.comp_apply]
      field_simp
  have value : ∫ y in (0 : ℝ)..1, Real.log (π * y) = Real.log π - 1 := by
    have h : ∫ y in (0 : ℝ)..1, Real.log (π * y)
        = ∫ y in (0 : ℝ)..1, (Real.log π + Real.log y) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => ?_)
      rw [Set.uIoc_of_le zero_le_one] at hy
      exact Real.log_mul Real.pi_ne_zero hy.1.ne'
    rw [h, intervalIntegral.integral_add intervalIntegrable_const
      intervalIntegral.intervalIntegrable_log', intervalIntegral.integral_const, integral_log]
    simp; ring
  have eq : ∀ᶠ n : ℕ in atTop, -(∫ y in (0 : ℝ)..1, G n y) = U n - Real.log n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h : ∫ y in (0 : ℝ)..1, G n y
        = ∫ y in (0 : ℝ)..1, (Real.log n + Real.log (2 * Real.sin (π * y / (2 * n)))) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => ?_)
      rw [Set.uIoc_of_le zero_le_one] at hy
      obtain ⟨h1, -⟩ := bounds n hn y hy
      have pos : 0 < 2 * n * Real.sin (π * y / (2 * n)) :=
        lt_of_lt_of_le (by have := hy.1; positivity) h1
      have s : Real.sin (π * y / (2 * n)) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at pos; exact lt_irrefl _ pos
      simp only [hG]
      rw [← Real.log_mul hn' (mul_ne_zero two_ne_zero s)]
      congr 1; ring
    have int : IntervalIntegrable (fun y => Real.log (2 * Real.sin (π * y / (2 * n)))) volume 0 1 := by
      refine MeromorphicOn.intervalIntegrable_log
        (f := fun y => 2 * Real.sin (π * y / (2 * n))) (fun x _ => ?_)
      refine AnalyticAt.meromorphicAt ?_
      exact analyticAt_const.mul (Real.analyticAt_sin.comp
        ((analyticAt_const.mul analyticAt_id).div_const))
    rw [h, intervalIntegral.integral_add intervalIntegrable_const int,
      intervalIntegral.integral_const]
    simp only [sub_zero, one_smul, U]
    ring
  have := (lim.neg).congr' eq
  rwa [value, neg_sub] at this

/-! ## The two intermediate statements -/

/-- Exponential rates of legal histories are also reached by rectangles. -/
def ClosingLemma : Prop :=
  ∀ n m : ℕ, 2 ≤ n → 0 < m → ∀ c : ℝ,
    (∃ᶠ t : ℕ in atTop, ∃ δ : ℕ → Bool, Real.exp (c * m * t) ≤ L n m δ t) →
      c ≤ mu n * Real.log 2

/-- Enough legal histories. -/
def ManyHistories : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧
    ∃ᶠ t : ℕ in atTop, ∃ δ : ℕ → Bool,
      Real.exp ((Real.log n + 1 - Real.log π - ε) * m * t) ≤ L n m δ t

lemma logb_e_div_pi : Real.logb 2 (Real.exp 1 / π) = (1 - Real.log π) / Real.log 2 := by
  unfold Real.logb
  rw [Real.log_div (Real.exp_pos 1).ne' Real.pi_ne_zero, Real.log_exp]

/-- Squeeze between the upper bound and a lower bound given by histories. -/
lemma tendsto_of_bounds (f : ℕ → ℝ) (up : ∀ n, 0 < n → f n ≤ U n / Real.log 2)
    (low : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.log n + 1 - Real.log π - ε ≤ f n * Real.log 2) :
    Tendsto (fun n : ℕ => f n - Real.logb 2 n) atTop (𝓝 (Real.logb 2 (Real.exp 1 / π))) := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have main : Tendsto (fun n : ℕ => f n * Real.log 2 - Real.log n) atTop (𝓝 (1 - Real.log π)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.1 tendsto_U_sub_log) (ε / 2) (by positivity)
    filter_upwards [h1, low (ε / 2) (by positivity), eventually_gt_atTop 0] with n h2 h3 hn
    rw [Real.dist_eq, abs_lt] at h2 ⊢
    have h4 := up n hn
    rw [le_div_iff₀ l2] at h4
    constructor <;> linarith [h2.1, h2.2]
  rw [logb_e_div_pi]
  refine (main.div_const (Real.log 2)).congr fun n => ?_
  unfold Real.logb
  field_simp

/-- `τ_n - log₂ n → log₂ (e / π)`, assuming `ManyHistories`. -/
theorem tau_limit (H : ManyHistories) :
    Tendsto (fun n : ℕ => tau n - Real.logb 2 n) atTop (𝓝 (Real.logb 2 (Real.exp 1 / π))) := by
  refine tendsto_of_bounds tau tau_le fun ε hε => ?_
  filter_upwards [H ε hε, eventually_gt_atTop 0] with n ⟨m, hm, h⟩ hn
  exact le_tau_of_histories hn hm _ h

/-- `μ_n - log₂ n → log₂ (e / π)`, assuming `ManyHistories` and `ClosingLemma`. -/
theorem mu_limit (H : ManyHistories) (C : ClosingLemma) :
    Tendsto (fun n : ℕ => mu n - Real.logb 2 n) atTop (𝓝 (Real.logb 2 (Real.exp 1 / π))) := by
  refine tendsto_of_bounds mu mu_le fun ε hε => ?_
  filter_upwards [H ε hε, eventually_ge_atTop 2] with n ⟨m, hm, h⟩ hn
  exact C n m hn hm _ h

/-- The finite lower bound for rectangles, assuming `ClosingLemma`. -/
theorem logb_le_mu (C : ClosingLemma) (n : ℕ) (hn : 2 ≤ n) :
    Real.logb 2 (((n : ℝ) + 1) / 2) ≤ mu n := by
  have h := C n 1 hn one_pos _ (frequently_single (by omega))
  unfold Real.logb
  rwa [div_le_iff₀ (Real.log_pos one_lt_two)]

/-- Consistency check: the rates allowed by `ManyHistories` do not contradict the upper bound. -/
theorem rate_le_U {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (c : ℝ)
    (h : ∃ᶠ t : ℕ in atTop, ∃ δ : ℕ → Bool, Real.exp (c * m * t) ≤ L n m δ t) : c ≤ U n :=
  (le_tau_of_histories hn hm c h).trans
    ((le_div_iff₀ (Real.log_pos one_lt_two)).1 (tau_le n hn))

/-- `μ_n ≤ τ_n`. -/
theorem mu_le_tau (n : ℕ) (hn : 0 < n) : mu n ≤ tau n := by
  refine Real.sSup_le (fun x hx => ?_) ?_
  · exact le_csSup (bddAbove_regionValues n hn) (rectValues_subset n hx)
  · refine le_trans ?_ (logb_le_tau n hn)
    refine Real.logb_nonneg one_lt_two ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

end RibbonTilings
