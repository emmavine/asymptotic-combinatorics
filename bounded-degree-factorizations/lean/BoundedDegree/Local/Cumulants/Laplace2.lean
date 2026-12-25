module

public import BoundedDegree.Local.Cumulants.Laplace

@[expose] public section

/-!
# The two Laplace estimates
-/

namespace BoundedDegree.Lap

open MeasureTheory Set Real Filter intervalIntegral
open scoped Topology

/-- The crude two-sided estimate, from concavity. -/
lemma lap_rough (c0 : ℝ) (hc0 : 0 < c0) : ∃ N1 : ℝ, 1 ≤ N1 ∧ ∀ N : ℝ, N1 ≤ N → ∀ (φ : ℝ → ℝ) (A s1 : ℝ),
    ContinuousOn φ (Icc (-c0) c0) →
    (∀ x : ℝ, |x| ≤ c0 → A + s1 * x - 3 / 2 * N * x ^ 2 ≤ φ x) →
    (∀ x : ℝ, |x| ≤ c0 → φ x ≤ A + s1 * x - N * x ^ 2 / 2) →
    0 < Real.sqrt (N / (2 * π)) * ∫ x in Icc (-c0) c0, exp (φ x) ∧
      |log (Real.sqrt (N / (2 * π)) * ∫ x in Icc (-c0) c0, exp (φ x)) - A| ≤ 2 + s1 ^ 2 / (2 * N) := by
  refine ⟨max 1 (1 / c0 ^ 2), le_max_left _ _, fun N hN φ A s1 hφ hlo hup => ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := by linarith
  set q := Real.sqrt N with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hN0
  have hqq : q ^ 2 = N := Real.sq_sqrt hN0.le
  have hqc : 1 / q ≤ c0 := by
    have h1 : 1 / c0 ^ 2 ≤ N := (le_max_right _ _).trans hN
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hq0]
    have h2 : (1 : ℝ) ^ 2 ≤ (c0 * q) ^ 2 := by rw [mul_pow, hqq]; linarith
    exact (abs_le_of_sq_le_sq' h2 (by positivity)).2
  have hcont : ContinuousOn (fun x => exp (φ x)) (Icc (-c0) c0) := hφ.rexp
  have hint : IntegrableOn (fun x => exp (φ x)) (Icc (-c0) c0) := hcont.integrableOn_Icc
  set I := ∫ x in Icc (-c0) c0, exp (φ x) with hI
  -- upper bound
  have hup' : I ≤ exp (A + s1 ^ 2 / (2 * N)) * Real.sqrt (2 * π / N) := by
    have e : ∀ x : ℝ, exp (A + s1 * x - N * x ^ 2 / 2)
        = exp (A + s1 ^ 2 / (2 * N)) * exp (-(N / 2) * (x - s1 / N) ^ 2) := by
      intro x
      rw [← exp_add]
      congr 1
      field_simp
      ring
    have hg : Integrable fun x : ℝ => exp (A + s1 ^ 2 / (2 * N)) * exp (-(N / 2) * (x - s1 / N) ^ 2) :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < N / 2)).comp_sub_right (s1 / N)).const_mul _
    have h1 : I ≤ ∫ x in Icc (-c0) c0, exp (A + s1 ^ 2 / (2 * N)) * exp (-(N / 2) * (x - s1 / N) ^ 2) := by
      refine setIntegral_mono_on hint hg.integrableOn measurableSet_Icc fun x hx => ?_
      rw [← e]
      exact exp_le_exp.2 (hup x (abs_le.2 hx))
    refine h1.trans ((setIntegral_le_integral hg (Eventually.of_forall fun x => by positivity)).trans
      (le_of_eq ?_))
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self (fun x => exp (-(N / 2) * x ^ 2)) (s1 / N),
      integral_gaussian]
    congr 2
    field_simp
  -- lower bound
  have hlo' : exp A * (2 * (1 / q) * exp (-(3 / 2))) ≤ I := by
    have cg : Continuous fun x : ℝ => exp (A + s1 * x - 3 / 2 * N * x ^ 2) := by fun_prop
    have h1 : ∫ x in (-c0)..c0, exp (A + s1 * x - 3 / 2 * N * x ^ 2) ≤ I := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_mono_on (cg.integrableOn_Icc) hint measurableSet_Icc fun x hx =>
        exp_le_exp.2 (hlo x (abs_le.2 hx))
    refine le_trans ?_ h1
    rw [int_sym _ c0 (cg.intervalIntegrable _ _) ((cg.comp continuous_neg).intervalIntegrable _ _)]
    have h2 : ∫ x in (-c0)..c0, exp A * exp (-(3 / 2) * N * x ^ 2)
        ≤ ∫ x in (-c0)..c0, (exp (A + s1 * x - 3 / 2 * N * x ^ 2)
          + exp (A + s1 * -x - 3 / 2 * N * (-x) ^ 2)) / 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun x _ => ?_
      · exact (by fun_prop : Continuous fun x : ℝ => exp A * exp (-(3 / 2) * N * x ^ 2)).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun x : ℝ => (exp (A + s1 * x - 3 / 2 * N * x ^ 2)
          + exp (A + s1 * -x - 3 / 2 * N * (-x) ^ 2)) / 2).intervalIntegrable _ _
      have e1 : exp (A + s1 * x - 3 / 2 * N * x ^ 2)
          = exp A * exp (-(3 / 2) * N * x ^ 2) * exp (s1 * x) := by
        rw [← exp_add, ← exp_add]; ring_nf
      have e2 : exp (A + s1 * -x - 3 / 2 * N * (-x) ^ 2)
          = exp A * exp (-(3 / 2) * N * x ^ 2) * exp (-(s1 * x)) := by
        rw [← exp_add, ← exp_add]; ring_nf
      rw [e1, e2, ← mul_add, mul_div_assoc, ← cosh_eq]
      exact le_mul_of_one_le_right (by positivity) (one_le_cosh _)
    refine le_trans ?_ h2
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have c3 : Continuous fun x : ℝ => exp (-(3 / 2) * N * x ^ 2) := by fun_prop
    have h3 : ∫ _x in (-(1 / q))..(1 / q), exp (-(3 / 2)) ≤ ∫ x in (-(1 / q))..(1 / q), exp (-(3 / 2) * N * x ^ 2) := by
      have : 0 ≤ 1 / q := by positivity
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (c3.intervalIntegrable _ _) fun x hx => exp_le_exp.2 ?_
      have h4 : x ^ 2 ≤ (1 / q) ^ 2 := sq_le_sq' hx.1 hx.2
      rw [div_pow, one_pow, hqq, le_div_iff₀ hN0] at h4
      nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3
    have e3 : (1 / q - -(1 / q)) * exp (-(3 / 2)) = 2 * (1 / q) * exp (-(3 / 2)) := by ring
    rw [e3] at h3
    refine h3.trans ?_
    refine intervalIntegral.integral_mono_interval (by linarith) ?_ hqc
      (Eventually.of_forall fun x => (exp_pos _).le) (c3.intervalIntegrable _ _)
    have : 0 ≤ 1 / q := by positivity
    linarith
  have hsq : Real.sqrt (N / (2 * π)) = q / Real.sqrt (2 * π) := by rw [sqrt_div hN0.le]
  have h2π : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  have hlow : exp (A - 2) ≤ Real.sqrt (N / (2 * π)) * I := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo' (Real.sqrt_nonneg _))
    rw [hsq]
    have e : q / Real.sqrt (2 * π) * (exp A * (2 * (1 / q) * exp (-(3 / 2))))
        = exp A * (2 * exp (-(3 / 2)) / Real.sqrt (2 * π)) := by field_simp
    rw [e, sub_eq_add_neg, exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [le_div_iff₀ h2π]
    have h3 : Real.sqrt (2 * π) ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have := pi_le_four
      linarith
    have h4 : exp (-2) * 3 ≤ 2 * exp (-(3 / 2)) := by
      have h5 : (3 : ℝ) / 2 ≤ exp (1 / 2) := by
        have := add_one_le_exp (1 / 2 : ℝ); linarith
      have e5 : exp (-(3 / 2)) = exp (-2) * exp (1 / 2) := by rw [← exp_add]; norm_num
      rw [e5]
      nlinarith [exp_pos (-2 : ℝ)]
    exact (mul_le_mul_of_nonneg_left h3 (exp_pos _).le).trans h4
  have hpos : 0 < Real.sqrt (N / (2 * π)) * I := (exp_pos _).trans_le hlow
  refine ⟨hpos, ?_⟩
  have hhigh : Real.sqrt (N / (2 * π)) * I ≤ exp (A + s1 ^ 2 / (2 * N)) := by
    refine (mul_le_mul_of_nonneg_left hup' (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [show Real.sqrt (N / (2 * π)) * (exp (A + s1 ^ 2 / (2 * N)) * Real.sqrt (2 * π / N))
      = exp (A + s1 ^ 2 / (2 * N)) * (Real.sqrt (N / (2 * π)) * Real.sqrt (2 * π / N)) by ring,
      ← Real.sqrt_mul (by positivity), show N / (2 * π) * (2 * π / N) = 1 by field_simp,
      Real.sqrt_one, mul_one]
  have l1 := (Real.le_log_iff_exp_le hpos).2 hlow
  have l2 := (Real.log_le_iff_le_exp hpos).2 hhigh
  have : 0 ≤ s1 ^ 2 / (2 * N) := by positivity
  rw [abs_le]
  constructor <;> linarith

lemma log_near {z : ℝ} (hz : |z| ≤ 1 / 2) : |log (1 + z) - z| ≤ 2 * z ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have h0 : 0 < 1 + z := by linarith
  have a := log_le_sub_one_of_pos h0
  have b := one_sub_inv_le_log_of_pos h0
  have c : z - 2 * z ^ 2 ≤ 1 - (1 + z)⁻¹ := by
    have e : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
    rw [e, le_div_iff₀ h0]
    nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1 + 2 * z by linarith)]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg z]

/-- Large-`t` conditions. -/
lemma exists_T (C c0 : ℝ) : ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
    1 / c0 ≤ t ∧ 128 * C ^ 2 ≤ t ∧ 8 ≤ t ∧ t ^ 30 * exp (-(t ^ 2 / 4)) ≤ 1 := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 15 (1 / 4) (by norm_num)
  have h2 := h.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)
  have h3 := (h2.eventually_le_const (u := 1) one_pos)
  obtain ⟨T, hT⟩ := eventually_atTop.1 h3
  refine ⟨max (max T 1) (max (max (1 / c0) (128 * C ^ 2)) 8), le_trans (le_max_right _ _) (le_max_left _ _),
    fun t ht => ?_⟩
  simp only [max_le_iff] at ht
  obtain ⟨⟨hT1, h1⟩, ⟨hc, hC⟩, h8⟩ := ht
  refine ⟨hc, hC, h8, ?_⟩
  have := hT t hT1
  simp only [Function.comp] at this
  have e : (t ^ 2) ^ (15 : ℝ) = t ^ 30 := by
    rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, rpow_natCast, ← pow_mul]
  rw [e] at this
  refine le_trans (le_of_eq ?_) this
  ring_nf

set_option maxHeartbeats 2000000 in
/-- The precise estimate. -/
theorem lap_precise (C c0 : ℝ) (hC : 1 ≤ C) (hc0 : 0 < c0) (hc1 : c0 ≤ 1) :
    ∃ K δ N1 : ℝ, 0 ≤ K ∧ 0 < δ ∧ 1 ≤ N1 ∧ ∀ N : ℝ, N1 ≤ N → ∀ (φ : ℝ → ℝ)
      (A s1 g t3 t4 α β γ η τ : ℝ),
      ContinuousOn φ (Icc (-c0) c0) → 0 ≤ η → η ≤ δ → 0 ≤ τ → τ ≤ δ →
      1 / (N * Real.sqrt N) ≤ τ → η / N ≤ τ → η ^ 2 / N ≤ C * τ → |γ| ≤ 1 → |g - 1 - γ / N| ≤ C * τ →
      |α| ≤ 1 → |β| ≤ 1 → |s1| ≤ C * η → |t3 - N * α| ≤ C * N * η → |t4 - N * β| ≤ C * N * η →
      (∀ x : ℝ, |x| ≤ c0 →
        |φ x - (A + s1 * x - g * N * x ^ 2 + t3 * x ^ 3 + t4 * x ^ 4)| ≤ C * N * |x| ^ 5) →
      (∀ x : ℝ, |x| ≤ c0 → φ x ≤ A + s1 * x - N * x ^ 2 / 2) →
      0 < Real.sqrt (N / (2 * π)) * ∫ x in Icc (-c0) c0, exp (φ x) ∧
      |log (Real.sqrt (N / (2 * π)) * ∫ x in Icc (-c0) c0, exp (φ x))
        - (A - log 2 / 2 - γ / (2 * N) + (3 * β / 4 + 15 * α ^ 2 / 16) / N)| ≤ K * τ := by
  obtain ⟨T, hT1, hT⟩ := exists_T C c0
  have C0 : 0 ≤ C := by linarith
  set K1 : ℝ := 1000 * C ^ 8 * Mn 20 with hK1
  have hK10 : 0 ≤ K1 := mul_nonneg (by positivity) (Mn_nonneg _)
  set Me : ℝ := exp C * Mn 0 with hMe
  have hMe0 : 0 ≤ Me := mul_nonneg (exp_pos _).le (Mn_nonneg _)
  set K3 : ℝ := K1 + 6 * Mn 6 + 2 * Me + 13 * (1 + C) with hK3
  have hK30 : 0 ≤ K3 := by
    have := Mn_nonneg 6
    have : 0 ≤ 13 * (1 + C) := by positivity
    linarith
  set δ : ℝ := 1 / (8 * C + 8 * K3 + 8) with hδ
  have hδ0 : 0 < δ := by positivity
  have hden : 0 < 8 * C + 8 * K3 + 8 := by positivity
  have hδ1 : δ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδC : C * δ ≤ 1 / 8 := by
    rw [hδ, mul_one_div, div_le_div_iff₀ hden (by norm_num)]; linarith
  have hδK : K3 * δ ≤ 1 / 8 := by
    rw [hδ, mul_one_div, div_le_div_iff₀ hden (by norm_num)]; linarith
  set K : ℝ := (8 + 2 * K3 ^ 2 * δ) * 2 + K3 + (4 + 4 * C ^ 2 * δ) + C with hK
  refine ⟨K, δ, T ^ 20, by positivity, hδ0, one_le_pow₀ hT1,
    fun N hN φ A s1 g t3 t4 α β γ η τ hφ hη0 hηδ hτ0 hτδ hτN hηN hη2 hγ hg hα hβ hs1 ht3 ht4
      htay hup => ?_⟩
  have hN1 : 1 ≤ N := (one_le_pow₀ hT1).trans hN
  have hN0 : 0 < N := by linarith
  -- the variable `t = N^{1/20}`
  obtain ⟨t, htN, htT⟩ : ∃ t : ℝ, t ^ 20 = N ∧ T ≤ t := by
    refine ⟨N ^ (((20 : ℕ) : ℝ)⁻¹), rpow_inv_natCast_pow hN0.le (by norm_num), ?_⟩
    have h1 := rpow_le_rpow (pow_nonneg (zero_le_one.trans hT1) 20) hN
      (inv_nonneg.2 (Nat.cast_nonneg 20))
    rwa [pow_rpow_inv_natCast (zero_le_one.trans hT1) (by norm_num)] at h1
  obtain ⟨tc, tC, t8, texp⟩ := hT t htT
  have t1 : 1 ≤ t := by linarith
  have t0 : 0 < t := by linarith
  set q : ℝ := t ^ 10 with hq
  have hq0 : 0 < q := pow_pos t0 _
  have hqN : q * q = N := by rw [hq, ← htN]; ring
  have hsq : Real.sqrt N = q := by rw [← hqN, Real.sqrt_mul_self hq0.le]
  rw [hsq] at hτN
  have hq1 : 1 ≤ q := one_le_pow₀ t1
  have hNq : 1 ≤ N * q := one_le_mul_of_one_le_of_one_le hN1 hq1
  have hτ1 : 1 / N ^ 2 ≤ τ := by
    refine le_trans (one_div_le_one_div_of_le (mul_pos hN0 hq0) ?_) hτN
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hqN ▸ le_mul_of_one_le_left hq0.le hq1) hN0.le
  have hN8 : 8 ≤ N := by
    rw [← htN]; exact t8.trans (le_self_pow₀ t1 (by norm_num))
  have htq : t ≤ c0 * q := by
    have h1 : 1 ≤ c0 * t := by
      rw [div_le_iff₀ hc0] at tc; linarith
    have h2 : t ≤ c0 * t ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 t0.le
      rw [one_mul] at this
      refine this.trans (le_of_eq (by ring))
    exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (by norm_num)) hc0.le)
  have hetail : exp (-(t ^ 2 / 4)) ≤ τ := by
    refine le_trans ?_ hτN
    have e : N * q = t ^ 30 := by rw [hq, ← htN]; ring
    rw [e, le_div_iff₀ (pow_pos t0 _), mul_comm]
    exact texp
  -- change of variables
  set h : ℝ → ℝ := fun u => φ (u / q) - A with hh
  have hmaps : ∀ u ∈ Icc (-(c0 * q)) (c0 * q), u / q ∈ Icc (-c0) c0 := by
    intro u hu
    rw [mem_Icc, le_div_iff₀ hq0, div_le_iff₀ hq0, neg_mul]
    exact hu
  have hhc : ContinuousOn (fun u => exp (h u)) (Icc (-(c0 * q)) (c0 * q)) := by
    refine ((hφ.comp (continuous_id.div_const q).continuousOn hmaps).sub continuousOn_const).rexp
  have hII : ∀ a b : ℝ, a ∈ Icc (-(c0 * q)) (c0 * q) → b ∈ Icc (-(c0 * q)) (c0 * q) →
      IntervalIntegrable (fun u => exp (h u)) volume a b := fun a b ha hb =>
    (hhc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hcq : 0 ≤ c0 * q := by positivity
  have m1 : -(c0 * q) ∈ Icc (-(c0 * q)) (c0 * q) := ⟨le_rfl, by linarith⟩
  have m2 : -t ∈ Icc (-(c0 * q)) (c0 * q) := ⟨by linarith, by linarith⟩
  have m3 : t ∈ Icc (-(c0 * q)) (c0 * q) := ⟨by linarith, htq⟩
  have m4 : c0 * q ∈ Icc (-(c0 * q)) (c0 * q) := ⟨by linarith, le_rfl⟩
  set J : ℝ := ∫ u in (-(c0 * q))..(c0 * q), exp (h u) with hJ
  have hIJ : Real.sqrt (N / (2 * π)) * ∫ x in Icc (-c0) c0, exp (φ x)
      = exp A * J / Real.sqrt (2 * π) := by
    have h1 : ∫ x in Icc (-c0) c0, exp (φ x) = q⁻¹ * (exp A * J) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have h2 := intervalIntegral.integral_comp_div (a := -(c0 * q)) (b := c0 * q)
        (fun x => exp (φ x)) hq0.ne'
      rw [neg_div, mul_div_assoc, div_self hq0.ne', mul_one, smul_eq_mul] at h2
      have h3 : ∫ u in (-(c0 * q))..(c0 * q), exp (φ (u / q)) = exp A * J := by
        rw [hJ, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        simp only [hh]
        rw [← exp_add]; ring_nf
      rw [h3] at h2
      rw [h2, inv_mul_cancel_left₀ hq0.ne']
    rw [h1, sqrt_div hN0.le, hsq]
    field_simp
  -- the two tails of `J`
  have hsplit : J = (∫ u in (-(c0 * q))..(-t), exp (h u)) + (∫ u in (-t)..t, exp (h u))
      + ∫ u in t..(c0 * q), exp (h u) := by
    rw [hJ, intervalIntegral.integral_add_adjacent_intervals (hII _ _ m1 m2) (hII _ _ m2 m3),
      intervalIntegral.integral_add_adjacent_intervals (hII _ _ m1 m3) (hII _ _ m3 m4)]
  have htail : ∀ a b : ℝ, a ∈ Icc (-(c0 * q)) (c0 * q) → b ∈ Icc (-(c0 * q)) (c0 * q) → a ≤ b →
      (∀ u ∈ Ioc a b, t ≤ |u|) → |∫ u in a..b, exp (h u)| ≤ Me * τ := by
    intro a b ha hb hab hW
    rw [intervalIntegral.integral_of_le hab]
    have hsub : Ioc a b ⊆ Icc (-(c0 * q)) (c0 * q) := fun u hu =>
      ⟨ha.1.trans hu.1.le, hu.2.trans hb.2⟩
    have := tail_le (W := t) t0.le (f := fun u => exp (h u)) (Ioc a b) measurableSet_Ioc hW (n := 0)
      (M := exp C) (exp_pos _).le (hhc.integrableOn_Icc.mono_set hsub) fun u hu => by
      have hu' := hsub hu
      have hx : |u / q| ≤ c0 := abs_le.2 (hmaps u hu')
      rw [abs_of_pos (exp_pos _), pow_zero, one_mul, ← exp_add, exp_le_exp]
      have h1 := hup _ hx
      have h2 : N * (u / q) ^ 2 = u ^ 2 := by rw [← hqN]; field_simp
      have h3 : s1 * (u / q) ≤ C := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine (mul_le_mul hs1 (hx.trans hc1) (abs_nonneg _) (by positivity)).trans ?_
        rw [mul_one]
        exact mul_le_of_le_one_right C0 (hηδ.trans (by linarith))
      simp only [hh]
      linarith
    refine this.trans ?_
    have e : exp C * exp (-(t ^ 2 / 4)) * ∫ u : ℝ, (1 + |u|) ^ 0 * exp (-(1 / 4) * u ^ 2)
        = Me * exp (-(t ^ 2 / 4)) := by rw [hMe]; unfold Mn; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hetail hMe0
  have T1 := htail _ _ m1 m2 (by linarith) fun u hu => by
    rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]
  have T2 := htail _ _ m3 m4 htq fun u hu => by
    rw [abs_of_nonneg (by linarith [hu.1])]; exact hu.1.le
  -- `g`
  have hγN : |γ / N| ≤ 1 / N := by
    rw [abs_div, abs_of_pos hN0]
    exact div_le_div_of_nonneg_right hγ hN0.le
  have hCτ : C * τ ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hτδ C0).trans hδC
  have hg1 : |g - 1| ≤ 1 / N + C * τ := by
    have e : g - 1 = (g - 1 - γ / N) + γ / N := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith [add_le_add hg hγN])
  have hN18 : 1 / N ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hN8
  have hg4 : |g - 1| ≤ 1 / 4 := hg1.trans (by linarith)
  obtain ⟨gl, gu⟩ := abs_le.1 hg4
  have g0 : 0 < g := by linarith
  -- the window
  set e3 : ℝ := t3 / N - α with he3d
  set e4 : ℝ := t4 / N - β with he4d
  have he3 : |e3| ≤ C * η := by
    have e : e3 = (t3 - N * α) / N := by rw [he3d]; field_simp
    rw [e, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    exact ht3.trans_eq (by ring)
  have he4 : |e4| ≤ C * η := by
    have e : e4 = (t4 - N * β) / N := by rw [he4d]; field_simp
    rw [e, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    exact ht4.trans_eq (by ring)
  set r : ℝ → ℝ := fun u => h u - (s1 * u / q - g * u ^ 2 + (α + e3) * u ^ 3 / q + (β + e4) * u ^ 4 / N)
    with hr
  have hrb : ∀ u ∈ Icc (-t) t, |r u| ≤ C * |u| ^ 5 / (N * q) := by
    intro u hu
    have hu' : u ∈ Icc (-(c0 * q)) (c0 * q) := ⟨by linarith [hu.1], hu.2.trans htq⟩
    have hx : |u / q| ≤ c0 := abs_le.2 (hmaps u hu')
    have h1 := htay _ hx
    have e : r u = φ (u / q) - (A + s1 * (u / q) - g * N * (u / q) ^ 2 + t3 * (u / q) ^ 3
        + t4 * (u / q) ^ 4) := by
      simp only [hr, hh, he3d, he4d]
      rw [← hqN]; field_simp; ring
    rw [e]
    refine h1.trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hq0, ← hqN]; field_simp
  set main : ℝ → ℝ := fun u => 1 + β / N * u ^ 4 + α ^ 2 / (2 * N) * u ^ 6 with hmain
  set err : ℝ → ℝ := fun u => (exp (h u) + exp (h (-u))) / 2 - exp (-g * u ^ 2) * main u with herr
  have herrb : ∀ u ∈ Icc (-t) t, |err u|
      ≤ 1000 * C ^ 8 * τ * ((1 + |u|) ^ 20 * exp (-(1 / 4) * u ^ 2)) := by
    intro u hu
    have hut : |u| ≤ t := abs_le.2 hu
    have hu2 : -u ∈ Icc (-t) t := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hP : 1 + |u| ≤ 2 * t := by linarith
    have hP5 : (1 + |u|) ^ 5 ≤ 32 * t ^ 5 := by
      refine (pow_le_pow_left₀ (by positivity) hP 5).trans_eq (by ring)
    have t5 : 128 * C ^ 2 ≤ t ^ 5 := tC.trans (le_self_pow₀ t1 (by norm_num))
    have hsE : 3 * C * (1 + |u|) ^ 5 / N ≤ 1 := by
      rw [div_le_one hN0]
      have h1 : 3 * C * (1 + |u|) ^ 5 ≤ (128 * C ^ 2) * t ^ 5 := by
        refine (mul_le_mul_of_nonneg_left hP5 (by positivity)).trans ?_
        have : C ≤ C ^ 2 := le_self_pow₀ hC (by norm_num)
        nlinarith only [this, pow_pos t0 5]
      refine h1.trans ((mul_le_mul_of_nonneg_right t5 (by positivity)).trans ?_)
      rw [← pow_add, ← htN]
      exact pow_le_pow_right₀ t1 (by norm_num)
    have hsO : 4 * C ^ 2 * (1 + |u|) ^ 5 / Real.sqrt N ≤ 1 := by
      rw [hsq, div_le_one hq0]
      have h1 : 4 * C ^ 2 * (1 + |u|) ^ 5 ≤ (128 * C ^ 2) * t ^ 5 := by
        refine (mul_le_mul_of_nonneg_left hP5 (by positivity)).trans_eq (by ring)
      refine h1.trans ((mul_le_mul_of_nonneg_right t5 (by positivity)).trans ?_)
      rw [← pow_add, hq]
    have hru := hrb u hu
    have hrm := hrb (-u) hu2
    rw [abs_neg] at hrm
    have pw := pointwise (C := C) (N := N) (u := u) (s1 := s1) (α := α) (e3 := e3) (β := β) (e4 := e4)
      (ru := r u) (rm := r (-u)) (τ := τ) (η := η) (P := 1 + |u|) hC hN1 rfl hs1 hη0
      (hηδ.trans (by linarith)) hτ0 (by rwa [hsq]) hηN hη2 hα hβ he3 he4 (by rwa [hsq]) (by rwa [hsq])
      hsE hsO
    rw [hsq] at pw
    set E : ℝ := (β + e4) * u ^ 4 / N + (r u + r (-u)) / 2 with hE
    set O : ℝ := (s1 * u + (α + e3) * u ^ 3) / q + (r u - r (-u)) / 2 with hO
    have y1 : h u = -g * u ^ 2 + (E + O) := by
      rw [hE, hO]
      have : h u = r u + (s1 * u / q - g * u ^ 2 + (α + e3) * u ^ 3 / q + (β + e4) * u ^ 4 / N) := by
        simp only [hr]; ring
      rw [this]; ring
    have y2 : h (-u) = -g * u ^ 2 + (E - O) := by
      rw [hE, hO]
      have : h (-u) = r (-u) + (s1 * (-u) / q - g * (-u) ^ 2 + (α + e3) * (-u) ^ 3 / q
          + (β + e4) * (-u) ^ 4 / N) := by
        simp only [hr]; ring
      rw [this]; ring
    have e : err u = exp (-g * u ^ 2) * (exp E * cosh O - main u) := by
      simp only [herr]
      rw [y1, y2, cosh_eq]
      simp only [sub_eq_add_neg, exp_add]
      ring
    rw [e, abs_mul, abs_of_pos (exp_pos _)]
    have hgw : exp (-g * u ^ 2) ≤ exp (-(1 / 4) * u ^ 2) := by
      rw [exp_le_exp]
      exact mul_le_mul_of_nonneg_right (neg_le_neg (by linarith only [gl])) (sq_nonneg u)
    refine (mul_le_mul hgw pw (abs_nonneg _) (exp_pos _).le).trans_eq ?_
    ring
  -- the middle integral
  have mW : (-t) ≤ t := by linarith
  have i1 := hII _ _ m2 m3
  have i2 : IntervalIntegrable (fun u => exp (h (-u))) volume (-t) t := by
    have := i1.comp_sub_left 0
    simp only [zero_sub, sub_neg_eq_add, zero_add] at this
    exact this.symm
  have cm : Continuous fun u => exp (-g * u ^ 2) * main u := by simp only [hmain]; fun_prop
  have cerr : IntervalIntegrable err volume (-t) t := by
    simp only [herr]
    exact ((i1.add i2).div_const 2).sub (cm.intervalIntegrable _ _)
  have hmid : ∫ u in (-t)..t, exp (h u)
      = (∫ u in (-t)..t, exp (-g * u ^ 2) * main u) + ∫ u in (-t)..t, err u := by
    rw [int_sym _ t i1 i2, ← intervalIntegral.integral_add (cm.intervalIntegrable _ _) cerr]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [herr]; ring
  have Eerr : |∫ u in (-t)..t, err u| ≤ K1 * τ := by
    rw [intervalIntegral.integral_of_le mW, ← Real.norm_eq_abs]
    have hI := int_weight 20 (b := 1 / 4) (by norm_num)
    refine (norm_integral_le_of_norm_le (g := fun u => 1000 * C ^ 8 * τ
      * ((1 + |u|) ^ 20 * exp (-(1 / 4) * u ^ 2))) (hI.const_mul _).integrableOn
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => by
        rw [Real.norm_eq_abs]; exact herrb u (Ioc_subset_Icc_self hu))).trans ?_
    rw [MeasureTheory.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (setIntegral_le_integral hI
      (Eventually.of_forall fun u => by positivity)) (by positivity)).trans_eq ?_
    rw [hK1]; unfold Mn; ring
  -- the Gaussian integral
  set F : ℝ → ℝ := fun u => (1 + β / N * u ^ 4 + α ^ 2 / (2 * N) * u ^ 6) * exp (-g * u ^ 2) with hF
  have hFi : Integrable F := by
    have e : F = fun u => u ^ (2 * 0) * exp (-g * u ^ 2) + β / N * (u ^ (2 * 2) * exp (-g * u ^ 2))
        + α ^ 2 / (2 * N) * (u ^ (2 * 3) * exp (-g * u ^ 2)) := by
      funext u; simp only [hF]; ring
    rw [e]
    exact ((gauss_int 0 g0).add ((gauss_int 2 g0).const_mul _)).add ((gauss_int 3 g0).const_mul _)
  have hfull := gauss_main g0 (β / N) (α ^ 2 / (2 * N))
  have hβN : |β / N| ≤ 1 := by
    rw [abs_div, abs_of_pos hN0, div_le_one hN0]; linarith
  have hαN : |α ^ 2 / (2 * N)| ≤ 1 := by
    rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 * N), div_le_one (by positivity)]
    have := pow_le_one₀ (n := 2) (abs_nonneg _) hα
    linarith
  have hFb : ∀ u : ℝ, |F u| ≤ 3 * ((1 + |u|) ^ 6 * exp (-(1 / 2) * u ^ 2)) := by
    intro u
    simp only [hF]
    rw [abs_mul, abs_of_pos (exp_pos _), ← mul_assoc]
    have P1 : (1 : ℝ) ≤ 1 + |u| := by linarith [abs_nonneg u]
    refine mul_le_mul ?_ (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [gl]) (sq_nonneg u))) (exp_pos _).le (by positivity)
    have up : ∀ k ≤ 6, |u| ^ k ≤ (1 + |u|) ^ 6 := fun k hk =>
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith) k).trans (pow_le_pow_right₀ P1 hk)
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_one, abs_mul, abs_mul (α ^ 2 / (2 * N)), abs_pow, abs_pow]
    have a1 := (mul_le_of_le_one_left (by positivity) hβN : |β / N| * |u| ^ 4 ≤ |u| ^ 4).trans
      (up 4 (by norm_num))
    have a2 := (mul_le_of_le_one_left (by positivity) hαN :
      |α ^ 2 / (2 * N)| * |u| ^ 6 ≤ |u| ^ 6).trans (up 6 le_rfl)
    have a0 : (1 : ℝ) ≤ (1 + |u|) ^ 6 := one_le_pow₀ P1
    linarith
  have htF : ∀ s : Set ℝ, MeasurableSet s → (∀ u ∈ s, t ≤ |u|) → |∫ u in s, F u| ≤ 3 * Mn 6 * τ := by
    intro s hs hW
    have := tail_le (W := t) t0.le (f := F) s hs hW (n := 6) (M := 3) (by norm_num) hFi.integrableOn
      fun u _ => hFb u
    refine this.trans ?_
    have e : 3 * exp (-(t ^ 2 / 4)) * ∫ u : ℝ, (1 + |u|) ^ 6 * exp (-(1 / 4) * u ^ 2)
        = 3 * Mn 6 * exp (-(t ^ 2 / 4)) := by unfold Mn; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hetail (mul_nonneg (by norm_num) (Mn_nonneg _))
  have hFsplit : ∫ u, F u = (∫ u in (-t)..t, F u) + ((∫ u in Iic (-t), F u) + ∫ u in Ioi t, F u) := by
    have h1 := intervalIntegral.integral_Iic_add_Ioi (b := t) (μ := volume) hFi.integrableOn
      hFi.integrableOn
    have h2 := intervalIntegral.integral_Iic_sub_Iic (a := -t) (b := t) (μ := volume) hFi.integrableOn
      hFi.integrableOn
    linarith
  have Emain : ∫ u in (-t)..t, exp (-g * u ^ 2) * main u = ∫ u in (-t)..t, F u := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hF, hmain]; ring
  have T3 := htF (Iic (-t)) measurableSet_Iic fun u hu => by
    have hu' : u ≤ -t := hu
    rw [abs_of_nonpos (by linarith)]; linarith
  have T4 := htF (Ioi t) measurableSet_Ioi fun u hu => by
    have hu' : t < u := hu
    rw [abs_of_nonneg (by linarith)]; exact hu'.le
  -- assembling `J`
  set S : ℝ := Real.sqrt (π / g) with hS
  set m : ℝ := 3 * β / 4 + 15 * α ^ 2 / 16 with hm
  set W : ℝ := 1 + β / N * (3 / (4 * g ^ 2)) + α ^ 2 / (2 * N) * (15 / (8 * g ^ 3)) with hW
  have hFfull : ∫ u, F u = S * W := hfull
  have hS1 : 1 ≤ S := by
    rw [hS, Real.one_le_sqrt, le_div_iff₀ g0]
    have := Real.pi_gt_three
    linarith
  have hWm : |W - (1 + m / N)| ≤ 13 * (1 + C) * τ := by
    have e : W - (1 + m / N) = (1 / N) * (3 * β / 4 * (1 / g ^ 2 - 1) + 15 * α ^ 2 / 16 * (1 / g ^ 3 - 1)) := by
      rw [hW, hm]; field_simp; ring
    have d1 : |1 / g ^ 2 - 1| ≤ 4 * |g - 1| := by
      have e1 : 1 / g ^ 2 - 1 = (1 - g) * ((1 + g) / g ^ 2) := by field_simp; ring
      rw [e1, abs_mul, abs_sub_comm, mul_comm (4 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (div_nonneg (by linarith only [g0]) (by positivity)), div_le_iff₀ (by positivity)]
      have := mul_nonneg (show (0 : ℝ) ≤ g - 3 / 4 by linarith only [gl]) g0.le
      nlinarith only [this, gl]
    have d2 : |1 / g ^ 3 - 1| ≤ 10 * |g - 1| := by
      have e1 : 1 / g ^ 3 - 1 = (1 - g) * ((1 + g + g ^ 2) / g ^ 3) := by field_simp; ring
      rw [e1, abs_mul, abs_sub_comm, mul_comm (10 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (div_nonneg (by positivity) (by positivity)), div_le_iff₀ (by positivity)]
      have : (3 / 4 : ℝ) ^ 3 ≤ g ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [gl]) 3
      have : g ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ g0.le (by linarith only [gu]) 2
      linarith
    have b1 : |3 * β / 4| ≤ 1 := by
      rw [abs_div, abs_mul, show |(3 : ℝ)| = 3 by norm_num, show |(4 : ℝ)| = 4 by norm_num]
      linarith
    have b2 : |15 * α ^ 2 / 16| ≤ 1 := by
      rw [abs_div, abs_mul, abs_pow, show |(15 : ℝ)| = 15 by norm_num,
        show |(16 : ℝ)| = 16 by norm_num]
      have := pow_le_one₀ (n := 2) (abs_nonneg _) hα
      linarith
    have inner : |3 * β / 4 * (1 / g ^ 2 - 1) + 15 * α ^ 2 / 16 * (1 / g ^ 3 - 1)| ≤ 14 * |g - 1| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul (15 * α ^ 2 / 16)]
      have a1 := (mul_le_of_le_one_left (abs_nonneg _) b1 :
        |3 * β / 4| * |1 / g ^ 2 - 1| ≤ |1 / g ^ 2 - 1|).trans d1
      have a2 := (mul_le_of_le_one_left (abs_nonneg _) b2 :
        |15 * α ^ 2 / 16| * |1 / g ^ 3 - 1| ≤ |1 / g ^ 3 - 1|).trans d2
      linarith
    have h1 : |g - 1| / N ≤ (1 + C / 8) * τ := by
      refine (div_le_div_of_nonneg_right hg1 hN0.le).trans ?_
      have e2 : (1 / N + C * τ) / N = 1 / N ^ 2 + C * τ * (1 / N) := by ring
      rw [e2, add_mul, one_mul]
      refine add_le_add hτ1 ?_
      refine (mul_le_mul_of_nonneg_left hN18 (mul_nonneg C0 hτ0)).trans_eq (by ring)
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / N)]
    refine (mul_le_mul_of_nonneg_left inner (by positivity)).trans ?_
    have e3' : 1 / N * (14 * |g - 1|) = 14 * (|g - 1| / N) := by ring
    rw [e3']
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    have : 0 ≤ C * τ := mul_nonneg C0 hτ0
    linarith only [mul_le_mul_of_nonneg_right hC hτ0, hτ0]
  have hJm : |J - S * (1 + m / N)| ≤ S * (K3 * τ) := by
    have e : J - S * (1 + m / N) = (∫ u in (-(c0 * q))..(-t), exp (h u))
        + (∫ u in t..(c0 * q), exp (h u)) + (∫ u in (-t)..t, err u)
        - ((∫ u in Iic (-t), F u) + ∫ u in Ioi t, F u) + S * (W - (1 + m / N)) := by
      have h1 : ∫ u in (-t)..t, F u = S * W - ((∫ u in Iic (-t), F u) + ∫ u in Ioi t, F u) := by
        rw [← hFfull]; linarith [hFsplit]
      rw [hsplit, hmid, Emain, h1]; ring
    have a1 : |(∫ u in (-(c0 * q))..(-t), exp (h u)) + (∫ u in t..(c0 * q), exp (h u))
        + (∫ u in (-t)..t, err u) - ((∫ u in Iic (-t), F u) + ∫ u in Ioi t, F u)|
          ≤ Me * τ + Me * τ + K1 * τ + (3 * Mn 6 * τ + 3 * Mn 6 * τ) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add T3 T4)))
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add T1 T2)) Eerr)
    have a2 : |S * (W - (1 + m / N))| ≤ S * (13 * (1 + C) * τ) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hWm (by linarith)
    have a3 : Me * τ + Me * τ + K1 * τ + (3 * Mn 6 * τ + 3 * Mn 6 * τ)
        ≤ S * ((K1 + 6 * Mn 6 + 2 * Me) * τ) := by
      have e2 : Me * τ + Me * τ + K1 * τ + (3 * Mn 6 * τ + 3 * Mn 6 * τ)
          = (K1 + 6 * Mn 6 + 2 * Me) * τ := by ring
      rw [e2]
      refine le_mul_of_one_le_left (mul_nonneg ?_ hτ0) hS1
      have := Mn_nonneg 6
      linarith
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (a1.trans a3) a2).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (le_of_eq (by rw [hK3]; ring)) (by linarith)
  -- logarithms
  set e : ℝ := J / S - 1 - m / N with he
  have heb : |e| ≤ K3 * τ := by
    have S0 : 0 < S := by linarith
    have e1 : e = (J - S * (1 + m / N)) / S := by rw [he]; field_simp; ring
    rw [e1, abs_div, abs_of_pos S0, div_le_iff₀ S0, mul_comm (K3 * τ)]
    exact hJm
  set z : ℝ := m / N + e with hz
  have hm2 : |m| ≤ 2 := by
    have a1 := pow_le_one₀ (n := 2) (abs_nonneg _) hα
    rw [sq_abs] at a1
    obtain ⟨b1, b2⟩ := abs_le.1 hβ
    have := sq_nonneg α
    rw [hm, abs_le]; constructor <;> linarith
  have hmN : |m / N| ≤ 2 / N := by
    rw [abs_div, abs_of_pos hN0]; exact div_le_div_of_nonneg_right hm2 hN0.le
  have hK3τ : K3 * τ ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hτδ hK30).trans hδK
  have h2N : 2 / N ≤ 1 / 4 := by
    rw [div_le_iff₀ hN0]; linarith
  have hz2 : |z| ≤ 1 / 2 := (abs_add_le _ _).trans (by linarith [heb.trans hK3τ, hmN.trans h2N])
  have hJz : J = S * (1 + z) := by
    have S0 : (0 : ℝ) < S := by linarith
    rw [hz, he]; field_simp; ring
  have h1z : 0 < 1 + z := by linarith [(abs_le.1 hz2).1]
  have hJ0 : 0 < J := by rw [hJz]; exact mul_pos (by linarith) h1z
  have h2π : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  rw [hIJ]
  refine ⟨div_pos (mul_pos (exp_pos _) hJ0) h2π, ?_⟩
  have hSπ : log S - log (Real.sqrt (2 * π)) = -(log 2 / 2) - log g / 2 := by
    rw [hS, log_sqrt (by positivity), log_sqrt (by positivity), log_div pi_pos.ne' g0.ne',
      log_mul two_ne_zero pi_pos.ne']
    ring
  have hlog : log (exp A * J / Real.sqrt (2 * π)) = A - log 2 / 2 - log g / 2 + log (1 + z) := by
    have S0 : (0 : ℝ) < S := by linarith
    rw [log_div (mul_pos (exp_pos _) hJ0).ne' h2π.ne', log_mul (exp_pos _).ne' hJ0.ne', log_exp, hJz,
      log_mul S0.ne' h1z.ne']
    linear_combination hSπ
  have hg2 : |g - 1| ≤ 1 / 2 := hg4.trans (by norm_num)
  have lg := log_near hg2
  rw [show 1 + (g - 1) = g by ring] at lg
  have lz := log_near hz2
  have hz3 : z ^ 2 ≤ (8 + 2 * K3 ^ 2 * δ) * τ := by
    have a1 : (m / N) ^ 2 ≤ 4 * τ := by
      have := pow_le_pow_left₀ (abs_nonneg _) hmN 2
      rw [sq_abs] at this
      refine this.trans ?_
      rw [div_pow]
      have e2 : (2 : ℝ) ^ 2 / N ^ 2 = 4 * (1 / N ^ 2) := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left hτ1 (by norm_num)
    have a2 : e ^ 2 ≤ K3 ^ 2 * δ * τ := by
      have := pow_le_pow_left₀ (abs_nonneg _) heb 2
      rw [sq_abs] at this
      refine this.trans ?_
      rw [mul_pow, pow_two τ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτδ (sq_nonneg _)) hτ0
    rw [hz]
    nlinarith only [a1, a2, sq_nonneg (m / N - e), hτ0]
  have hg3 : (g - 1) ^ 2 ≤ (2 + 2 * C ^ 2 * δ) * τ := by
    have a1 : (1 / N) ^ 2 ≤ τ := by rw [div_pow, one_pow]; exact hτ1
    have a2 : (C * τ) ^ 2 ≤ C ^ 2 * δ * τ := by
      rw [mul_pow, pow_two τ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτδ (sq_nonneg _)) hτ0
    have := pow_le_pow_left₀ (abs_nonneg _) hg1 2
    rw [sq_abs] at this
    nlinarith only [this, a1, a2, sq_nonneg (1 / N - C * τ), hτ0]
  rw [hlog]
  have final : A - log 2 / 2 - log g / 2 + log (1 + z) - (A - log 2 / 2 - γ / (2 * N) + m / N)
      = (log (1 + z) - z) + e - (log g - (g - 1)) / 2 - (g - 1 - γ / N) / 2 := by
    rw [hz]; ring
  rw [final]
  have b1 : |log (1 + z) - z| ≤ (8 + 2 * K3 ^ 2 * δ) * 2 * τ :=
    lz.trans (by linarith [mul_le_mul_of_nonneg_left hz3 (show (0 : ℝ) ≤ 2 by norm_num)])
  have b2 : |(log g - (g - 1)) / 2| ≤ (4 + 4 * C ^ 2 * δ) * τ := by
    rw [abs_div, abs_two]
    have h0 : 0 ≤ (2 + 2 * C ^ 2 * δ) * τ := mul_nonneg (by positivity) hτ0
    have : (4 + 4 * C ^ 2 * δ) * τ = 2 * ((2 + 2 * C ^ 2 * δ) * τ) := by ring
    rw [this]
    linarith [lg.trans (mul_le_mul_of_nonneg_left hg3 (show (0 : ℝ) ≤ 2 by norm_num))]
  have b3 : |(g - 1 - γ / N) / 2| ≤ C * τ := by
    rw [abs_div, abs_two]
    have := mul_nonneg C0 hτ0
    linarith
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add b1 heb)) b2)) b3).trans (le_of_eq ?_))
  rw [hK]; ring

end BoundedDegree.Lap
