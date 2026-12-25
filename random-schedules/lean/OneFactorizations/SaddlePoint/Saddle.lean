module

public import Mathlib

@[expose] public section

/-!
# Saddle point for `∫ x^(n-1/2) e^(-nx) exp (F x) dx`, `F = o(n)` holomorphic near `1`

No Rouché theorem and no Laplace method: the critical point is a fixed point of a contraction and
the contour is deformed along the ray `x_t • [3/4, 5/4]`.
-/

namespace OneFactorizations.Saddle

open Complex Set Filter MeasureTheory Metric
open scoped Topology Real

noncomputable section

/-- The smallness of `F / n`. -/
def δ : ℝ := 1 / 1000000

lemma log_sub_le {y : ℝ} (hy : 0 < y) (h : y ≤ 4 / 5 ∨ 6 / 5 ≤ y) :
    Real.log y - y ≤ -1 - 1 / 100 := by
  have key : ∀ a : ℝ, 0 < a → Real.log y ≤ Real.log a + (y / a - 1) := by
    intro a ha
    have := Real.log_le_sub_one_of_pos (div_pos hy ha)
    rw [Real.log_div hy.ne' ha.ne'] at this
    linarith
  rcases h with h | h
  · have h1 := key (4 / 5) (by norm_num)
    have h2 : (2 : ℝ) * (1 / 4) / (1 / 4 + 2) ≤ Real.log (1 + 1 / 4) :=
      Real.le_log_one_add_of_nonneg (by norm_num)
    have h3 : Real.log (4 / 5) = -Real.log (1 + 1 / 4) := by
      rw [← Real.log_inv]; norm_num
    norm_num at h2 h3
    linarith
  · have h1 := key (6 / 5) (by norm_num)
    have h2 : Real.log (6 / 5) ≤ 19 / 100 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by norm_num))
      norm_num
    linarith

/-- The unperturbed weight. -/
def wt (n : ℕ) (u : ℝ) : ℝ := Real.exp (-(1 / 2) * Real.log u + n * (Real.log u - u + 1))

lemma wt_le {n : ℕ} {u : ℝ} (hu : u ∈ Icc (3 / 4 : ℝ) (5 / 4)) :
    wt n u ≤ 2 * Real.exp (-(n * (u - 1) ^ 2 / 6)) := by
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have h1 : Real.log u - u + 1 ≤ -((u - 1) ^ 2 / 6) := by
    set r := Real.sqrt u with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hu0
    have hr2 : r ^ 2 = u := Real.sq_sqrt hu0.le
    have h2 : Real.log u ≤ 2 * (r - 1) := by
      have := Real.log_le_sub_one_of_pos hr0
      rw [hr, Real.log_sqrt hu0.le] at this
      linarith
    have h3 : r ≤ 9 / 8 := by nlinarith [hu.2]
    have h4 : (u - 1) ^ 2 = (r - 1) ^ 2 * (r + 1) ^ 2 := by rw [← hr2]; ring
    have h5 : (r + 1) ^ 2 ≤ 6 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg (r - 1))]
  have h6 : -(1 / 2) * Real.log u ≤ 1 / 2 := by
    have h7 := Real.one_sub_inv_le_log_of_pos hu0
    have h8 : u⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hu0 two_pos]; linarith [hu.1]
    linarith
  have h9 : Real.exp (1 / 2) ≤ 2 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  unfold wt
  rw [Real.exp_add]
  refine mul_le_mul ((Real.exp_le_exp.2 h6).trans h9) (Real.exp_le_exp.2 ?_)
    (Real.exp_nonneg _) two_pos.le
  have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
  linarith

lemma le_wt {n : ℕ} {u : ℝ} (hn : 16 ≤ n) (hu : n * (u - 1) ^ 2 ≤ 1) : 1 / 5 ≤ wt n u := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (u - 1) ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg (u - 1)]
  have hs' := abs_le_of_sq_le_sq' (a := u - 1) (b := 1 / 4) (by norm_num; linarith) (by norm_num)
  have hu0 : (0 : ℝ) < u := by linarith [hs'.1]
  have h1 : -(4 / 3 * (u - 1) ^ 2) ≤ Real.log u - u + 1 := by
    have h2 := Real.one_sub_inv_le_log_of_pos hu0
    have h3 : 1 - u⁻¹ - u + 1 = -((u - 1) ^ 2 / u) := by field_simp; ring
    have h4 : (u - 1) ^ 2 / u ≤ 4 / 3 * (u - 1) ^ 2 := by
      rw [div_le_iff₀ hu0]
      nlinarith [sq_nonneg (u - 1), hs'.1]
    linarith
  have h5 : -(1 / 8) ≤ -(1 / 2) * Real.log u := by
    have := Real.log_le_sub_one_of_pos hu0
    linarith [hs'.2]
  have h6 : Real.exp (-(3 / 2)) ≤ wt n u := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    nlinarith
  refine le_trans ?_ h6
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (Real.exp_pos _) ?_
  have h7 : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h8 : Real.exp 1 ^ 3 ≤ 25 := by
    refine (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_d9.le 3).trans ?_
    norm_num
  nlinarith [Real.exp_pos (3 / 2)]

lemma continuousOn_wt (n : ℕ) : ContinuousOn (wt n) (Icc (3 / 4 : ℝ) (5 / 4)) := by
  have h : ContinuousOn Real.log (Icc (3 / 4 : ℝ) (5 / 4)) :=
    Real.continuousOn_log.mono fun u hu h => by
      rw [mem_singleton_iff] at h; subst h; norm_num at hu
  exact Real.continuous_exp.comp_continuousOn (by fun_prop)

/-- The Gaussian weight with a small complex perturbation has a non-zero integral. -/
lemma central_lower (n : ℕ) (hn : 16 ≤ n) (E : ℝ → ℂ)
    (hE : ContinuousOn E (Icc (3 / 4 : ℝ) (5 / 4)))
    (hb : ∀ u ∈ Icc (3 / 4 : ℝ) (5 / 4), ‖E u‖ ≤ 256 * δ * n * (u - 1) ^ 2) :
    3 / 10 / Real.sqrt n ≤ ‖∫ u in (3 / 4 : ℝ)..(5 / 4), (wt n u : ℂ) * Complex.exp (E u)‖ := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set s := Real.sqrt n with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hn0
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hs4 : 4 ≤ s := by nlinarith
  have hle : (3 / 4 : ℝ) ≤ 5 / 4 := by norm_num
  have hIcc : uIcc (3 / 4 : ℝ) (5 / 4) = Icc (3 / 4 : ℝ) (5 / 4) := uIcc_of_le hle
  have hw : ContinuousOn (fun u => (wt n u : ℂ)) (Icc (3 / 4 : ℝ) (5 / 4)) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_wt n)
  have hi1 : IntervalIntegrable (fun u => (wt n u : ℂ)) volume (3 / 4) (5 / 4) :=
    (hIcc ▸ hw).intervalIntegrable
  have hi2 : IntervalIntegrable (fun u => (wt n u : ℂ) * Complex.exp (E u)) volume (3 / 4) (5 / 4) :=
    (hIcc ▸ hw.mul (Complex.continuous_exp.comp_continuousOn hE)).intervalIntegrable
  -- the main term
  have hmain : 2 / 5 / s ≤ ∫ u in (3 / 4 : ℝ)..(5 / 4), wt n u := by
    have h1 : s⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ hs0 (by norm_num)]; linarith
    have h2 : 0 < s⁻¹ := inv_pos.2 hs0
    have hsub : ∫ u in (1 - s⁻¹)..(1 + s⁻¹), wt n u ≤ ∫ u in (3 / 4 : ℝ)..(5 / 4), wt n u := by
      refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Eventually.of_forall fun u => (Real.exp_nonneg _)) ?_
      exact (hIcc ▸ continuousOn_wt n).intervalIntegrable
    refine le_trans ?_ hsub
    have hlow : ∫ _u in (1 - s⁻¹)..(1 + s⁻¹), (1 / 5 : ℝ) ≤ ∫ u in (1 - s⁻¹)..(1 + s⁻¹), wt n u := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_
        fun u hu => ?_
      · refine (ContinuousOn.mono (continuousOn_wt n) ?_).intervalIntegrable
        rw [uIcc_of_le (by linarith)]
        exact Icc_subset_Icc (by linarith) (by linarith)
      · refine le_wt hn ?_
        have h3 : (u - 1) ^ 2 ≤ s⁻¹ ^ 2 := by
          refine sq_le_sq' (by linarith [hu.1]) (by linarith [hu.2])
        refine (mul_le_mul_of_nonneg_left h3 hn0.le).trans_eq ?_
        rw [inv_pow, hs2, mul_inv_cancel₀ hn0.ne']
    refine le_trans (le_of_eq ?_) hlow
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- the error term
  set K : ℝ := 256 * δ with hK
  have hK0 : 0 ≤ K := by rw [hK, δ]; norm_num
  have hK1 : K ≤ 1 / 24 := by rw [hK, δ]; norm_num
  have hptw : ∀ u ∈ Icc (3 / 4 : ℝ) (5 / 4),
      ‖(wt n u : ℂ) * Complex.exp (E u) - (wt n u : ℂ)‖ ≤
        32 * K * Real.exp (-(n / 16) * (u - 1) ^ 2) := by
    intro u hu
    have hw0 : 0 ≤ wt n u := Real.exp_nonneg _
    set y : ℝ := n * (u - 1) ^ 2 with hy
    have hy0 : 0 ≤ y := by positivity
    have hEu : ‖E u‖ ≤ K * y := (hb u hu).trans_eq (by rw [hy]; ring)
    have hexp : ‖Complex.exp (E u) - 1‖ ≤ K * y * Real.exp (K * y) := by
      have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (E u) 1
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one] at h1
      refine h1.trans (mul_le_mul hEu (Real.exp_le_exp.2 hEu) (Real.exp_nonneg _)
        (mul_nonneg hK0 hy0))
    have h2 : ‖(wt n u : ℂ) * Complex.exp (E u) - (wt n u : ℂ)‖ =
        wt n u * ‖Complex.exp (E u) - 1‖ := by
      rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
    have h3 : wt n u ≤ 2 * Real.exp (-(y / 6)) := wt_le hu
    rw [h2]
    refine (mul_le_mul h3 hexp (norm_nonneg _) (by positivity)).trans ?_
    have e1 : 2 * Real.exp (-(y / 6)) * (K * y * Real.exp (K * y)) =
        2 * K * (y * Real.exp (-(y / 6) + K * y)) := by rw [Real.exp_add]; ring
    have e2 : -(n / 16 : ℝ) * (u - 1) ^ 2 = -(y / 16) := by rw [hy]; ring
    rw [e1, e2, show 32 * K * Real.exp (-(y / 16)) = 2 * K * (16 * Real.exp (-(y / 16))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : y ≤ 16 * Real.exp (y / 16) := by
      have := Real.add_one_le_exp (y / 16)
      linarith
    have h5 : -(y / 6) + K * y ≤ -(y / 8) := by
      have := mul_le_mul_of_nonneg_right hK1 hy0
      linarith
    refine (mul_le_mul h4 (Real.exp_le_exp.2 h5) (Real.exp_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have herr : ‖(∫ u in (3 / 4 : ℝ)..(5 / 4), (wt n u : ℂ) * Complex.exp (E u)) -
      ∫ u in (3 / 4 : ℝ)..(5 / 4), (wt n u : ℂ)‖ ≤ 1 / 10 / s := by
    rw [← intervalIntegral.integral_sub hi2 hi1]
    have hg : Integrable fun u : ℝ => 32 * K * Real.exp (-(n / 16) * (u - 1) ^ 2) :=
      ((integrable_exp_neg_mul_sq (b := n / 16) (by positivity)).comp_sub_right 1).const_mul _
    refine (intervalIntegral.norm_integral_le_of_norm_le hle
      (Eventually.of_forall fun u hu => hptw u (Ioc_subset_Icc_self hu))
      hg.intervalIntegrable).trans ?_
    rw [intervalIntegral.integral_of_le hle]
    refine (setIntegral_le_integral hg
      (Eventually.of_forall fun u => mul_nonneg (by positivity) (Real.exp_nonneg _))).trans ?_
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(n / 16) * u ^ 2)) 1, integral_gaussian]
    have h1 : Real.sqrt (π / (n / 16)) ≤ 8 / s := by
      rw [Real.sqrt_le_left (by positivity), div_pow, hs2, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hn0.le
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hs0.le
    rw [hK, δ]; norm_num
  have hreal : ‖∫ u in (3 / 4 : ℝ)..(5 / 4), (wt n u : ℂ)‖ = ∫ u in (3 / 4 : ℝ)..(5 / 4), wt n u := by
    rw [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_of_nonneg]
    exact le_trans (by positivity) hmain
  have h1 := norm_le_norm_add_norm_sub
    (∫ u in (3 / 4 : ℝ)..(5 / 4), (wt n u : ℂ) * Complex.exp (E u))
    (∫ u in (3 / 4 : ℝ)..(5 / 4), (wt n u : ℂ))
  rw [hreal] at h1
  have e : 2 / 5 / s - 1 / 10 / s = 3 / 10 / s := by ring
  linarith

/-- Cauchy's estimate on a slightly smaller disc. -/
lemma norm_deriv_le_disc (F : ℂ → ℂ) (R r ρ M : ℝ) (hρ : 0 < ρ) (h : r + ρ ≤ R)
    (hF : ∀ z ∈ closedBall (1 : ℂ) R, DifferentiableAt ℂ F z)
    (hM : ∀ z ∈ closedBall (1 : ℂ) R, ‖F z‖ ≤ M) :
    ∀ z ∈ closedBall (1 : ℂ) r, ‖deriv F z‖ ≤ M / ρ := by
  intro z hz
  have hsub : closedBall z ρ ⊆ closedBall (1 : ℂ) R :=
    closedBall_subset_closedBall' (by rw [mem_closedBall] at hz; linarith)
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ ?_
    fun w hw => hM w (hsub (sphere_subset_closedBall hw))
  exact DifferentiableOn.diffContOnCl fun w hw =>
    (hF w (hsub (closure_ball_subset_closedBall hw))).differentiableWithinAt

/-- The critical point. -/
lemma saddle (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ)
    (h1 : ∀ z ∈ closedBall (1 : ℂ) (1 / 16), ‖deriv F z‖ ≤ 8 * δ * n)
    (h2 : ∀ x ∈ closedBall (1 : ℂ) (1 / 16), ∀ y ∈ closedBall (1 : ℂ) (1 / 16),
      ‖deriv F x - deriv F y‖ ≤ 128 * δ * n * ‖x - y‖) :
    ∃ x : ℂ, ‖x - 1‖ ≤ 16 * δ ∧ x * deriv F x = n * (x - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨a, ha⟩ : ∃ a : ℂ → ℂ, a = fun x => deriv F x / n := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ → ℂ, T = fun x => (1 - a x)⁻¹ := ⟨_, rfl⟩
  have hab : ∀ x ∈ closedBall (1 : ℂ) (1 / 16), ‖a x‖ ≤ 8 * δ ∧ 1 / 2 ≤ ‖1 - a x‖ := by
    intro x hx
    have h3 : ‖a x‖ ≤ 8 * δ := by
      rw [ha]
      simp only [norm_div, Complex.norm_natCast]
      rw [div_le_iff₀ hn0]
      exact h1 x hx
    refine ⟨h3, ?_⟩
    have h4 := norm_sub_norm_le (1 : ℂ) (a x)
    rw [norm_one] at h4
    have h5 : (8 : ℝ) * δ ≤ 1 / 2 := by rw [δ]; norm_num
    linarith
  have hne : ∀ x ∈ closedBall (1 : ℂ) (1 / 16), 1 - a x ≠ 0 := by
    intro x hx h
    have := (hab x hx).2
    rw [h, norm_zero] at this
    linarith
  have hT1 : ∀ x ∈ closedBall (1 : ℂ) (1 / 16), ‖T x - 1‖ ≤ 16 * δ := by
    intro x hx
    have e : T x - 1 = a x / (1 - a x) := by
      have := hne x hx
      rw [hT]; field_simp; ring
    rw [e, norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hab x hx).2)]
    have := mul_le_mul_of_nonneg_left (hab x hx).2 (show (0 : ℝ) ≤ 16 * δ by rw [δ]; norm_num)
    linarith [(hab x hx).1]
  have hmaps : MapsTo T (closedBall (1 : ℂ) (1 / 16)) (closedBall (1 : ℂ) (1 / 16)) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    exact (hT1 x hx).trans (by rw [δ]; norm_num)
  have hlip : ContractingWith (1 / 2) (hmaps.restrict T _ _) := by
    refine ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1), LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    change dist (T x) (T y) ≤ ((1 / 2 : NNReal) : ℝ) * dist x y
    rw [dist_eq_norm, dist_eq_norm]
    have e : T x - T y = (a x - a y) / ((1 - a x) * (1 - a y)) := by
      have := hne x hx
      have := hne y hy
      rw [hT]; field_simp; ring
    have h3 : ‖a x - a y‖ ≤ 128 * δ * ‖x - y‖ := by
      rw [ha]
      simp only [← sub_div, norm_div, Complex.norm_natCast]
      rw [div_le_iff₀ hn0]
      exact (h2 x hx y hy).trans_eq (by ring)
    have h4 : 1 / 4 ≤ ‖(1 - a x) * (1 - a y)‖ := by
      rw [norm_mul]
      have := mul_le_mul (hab x hx).2 (hab y hy).2 (by norm_num) (norm_nonneg _)
      linarith
    rw [e, norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) h4)]
    have h5 := mul_le_mul_of_nonneg_left h4
      (show (0 : ℝ) ≤ ((1 / 2 : NNReal) : ℝ) * ‖x - y‖ by positivity)
    refine h3.trans (le_trans ?_ h5)
    have h6 : (128 : ℝ) * δ ≤ ((1 / 2 : NNReal) : ℝ) * (1 / 4) := by rw [δ]; push_cast; norm_num
    exact (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)).trans_eq (by ring)
  obtain ⟨x, hx, hfix, -⟩ := hlip.exists_fixedPoint' (isClosed_closedBall.isComplete) hmaps
    (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 16)) (edist_ne_top _ _)
  have hfix' : T x = x := hfix
  refine ⟨x, ?_, ?_⟩
  · have := hT1 x hx
    rwa [hfix'] at this
  · have h3 := hne x hx
    have h4 : x * (1 - a x) = 1 := by
      have h6 : T x * (1 - a x) = 1 := by
        rw [hT]; exact inv_mul_cancel₀ h3
      rwa [hfix'] at h6
    have h5 : x * a x = x - 1 := by linear_combination -h4
    rw [← h5, ha]
    field_simp

/-- The holomorphic integrand. -/
def hh (n : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (((n : ℂ) - 1 / 2) * Complex.log z - n * z + F z)

lemma norm_hh (n : ℕ) (F : ℂ → ℂ) (z : ℂ) :
    ‖hh n F z‖ = Real.exp (((n : ℝ) - 1 / 2) * Real.log ‖z‖ - n * z.re + (F z).re) := by
  rw [hh, Complex.norm_exp]
  congr 1
  simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.log_re]

/-- Integral along a segment from a primitive. -/
lemma segment_eq (h H : ℂ → ℂ) (U : Set ℂ) (hH : ∀ z ∈ U, HasDerivAt H (h z) z)
    (hc : ContinuousOn h U) (z0 v : ℂ) (a b : ℝ) (hU : ∀ s ∈ uIcc a b, z0 + (s : ℂ) * v ∈ U) :
    H (z0 + b * v) - H (z0 + a * v) = ∫ s in a..b, h (z0 + s * v) * v := by
  have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun s : ℝ => H (z0 + s * v)) (h (z0 + s * v) * v) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => z0 + (s : ℂ) * v) v s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.mul_const v).const_add z0
    exact (hH _ (hU s hs)).comp s h1
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt hd ?_).symm
  refine ContinuousOn.intervalIntegrable ?_
  exact (hc.comp (by fun_prop) hU).mul continuousOn_const

/-- The side pieces of the deformed contour. -/
lemma connector (n : ℕ) (F H : ℂ → ℂ) (hH : ∀ z ∈ ball (1 : ℂ) (3 / 8), HasDerivAt H (hh n F z) z)
    (hc : ContinuousOn (hh n F) (ball (1 : ℂ) (3 / 8)))
    (hM : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖F z‖ ≤ δ * n) (x : ℂ) (hx : ‖x - 1‖ ≤ 16 * δ)
    (a : ℝ) (ha : a = 3 / 4 ∨ a = 5 / 4) :
    ‖H (a * x) - H a‖ ≤ 3 * Real.exp (-n) * Real.exp (-(n / 200)) := by
  have ha0 : 0 ≤ a ∧ a ≤ 5 / 4 ∧ 3 / 4 ≤ a ∧ |a - 1| = 1 / 4 := by
    rcases ha with rfl | rfl <;> norm_num [abs_div]
  obtain ⟨ha0, ha1, ha2, ha3⟩ := ha0
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1, ‖(a : ℂ) + s * (a * (x - 1)) - a‖ ≤ 20 * δ := by
    intro s hs
    rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ha0]
    have h1 : a * ‖x - 1‖ ≤ 5 / 4 * (16 * δ) := mul_le_mul ha1 hx (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul hs.2 h1 (by positivity) zero_le_one
    linarith
  have h20 : (20 : ℝ) * δ ≤ 1 / 100 := by rw [δ]; norm_num
  have hmem : ∀ s ∈ uIcc (0 : ℝ) 1, (a : ℂ) + s * (a * (x - 1)) ∈ ball (1 : ℂ) (3 / 8) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    rw [mem_ball, dist_eq_norm]
    have h1 := norm_sub_le_norm_sub_add_norm_sub ((a : ℂ) + s * (a * (x - 1))) a 1
    have h2 : ‖(a : ℂ) - 1‖ = 1 / 4 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ha3]
    linarith [hstep s hs]
  have e : (a : ℂ) * x = a + ((1 : ℝ) : ℂ) * (a * (x - 1)) := by push_cast; ring
  have e0 : (a : ℂ) = a + ((0 : ℝ) : ℂ) * (a * (x - 1)) := by simp
  have h1 := segment_eq _ H _ hH hc (a : ℂ) (a * (x - 1)) 0 1 hmem
  rw [← e, ← e0] at h1
  rw [h1]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 3 * Real.exp (-n) * Real.exp (-(n / 200))) fun s hs => ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one] at hs
  have hs' := Ioc_subset_Icc_self hs
  set z : ℂ := (a : ℂ) + s * (a * (x - 1)) with hz
  have hza : ‖z - a‖ ≤ 20 * δ := hstep s hs'
  have habs : |‖z‖ - a| ≤ 20 * δ := by
    have := (abs_norm_sub_norm_le z (a : ℂ)).trans hza
    rwa [Complex.norm_real, Real.norm_of_nonneg ha0] at this
  rw [abs_le] at habs
  have hzlo : 1 / 2 ≤ ‖z‖ := by linarith
  have hz0 : 0 < ‖z‖ := by linarith
  have him : |z.im| ≤ 20 * δ := by
    have := (Complex.abs_im_le_norm (z - a)).trans hza
    simpa using this
  have hre : ‖z‖ - 20 * δ ≤ z.re := by
    have h2 := Complex.norm_le_abs_re_add_abs_im z
    have h3 : |z.re - a| ≤ 20 * δ := by
      have := (Complex.abs_re_le_norm (z - a)).trans hza
      simpa using this
    rw [abs_le] at h3
    have h4 : 0 ≤ z.re := by linarith
    rw [abs_of_nonneg h4] at h2
    linarith
  have hF : (F z).re ≤ δ * n := by
    refine (Complex.re_le_norm _).trans (hM z ?_)
    have := hmem s (by rw [uIcc_of_le zero_le_one]; exact hs')
    exact closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall this)
  have hlog : Real.log ‖z‖ - ‖z‖ ≤ -1 - 1 / 100 := by
    refine log_sub_le hz0 ?_
    rcases ha with rfl | rfl
    · left; linarith
    · right; linarith
  have hhalf : -(1 / 2) * Real.log ‖z‖ ≤ 1 / 2 := by
    have h2 := Real.one_sub_inv_le_log_of_pos hz0
    have h3 : ‖z‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hz0 two_pos]; linarith
    linarith
  have hv : ‖(a : ℂ) * (x - 1)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0]
    refine (mul_le_mul ha1 hx (norm_nonneg _) (by norm_num)).trans ?_
    rw [δ]; norm_num
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hv).trans ?_
  have h3 : Real.exp (1 / 2) ≤ 3 :=
    (Real.exp_le_exp.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans Real.exp_one_lt_three.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)) (Real.exp_nonneg _))
  rw [norm_hh, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left (show Real.log ‖z‖ - z.re ≤ -1 - 1 / 100 + 20 * δ by
    linarith) hn0
  have h5 := mul_le_mul_of_nonneg_left
    (show 21 * δ ≤ 1 / 200 by rw [δ]; norm_num) hn0
  linarith

/-- The central part, after deforming the contour. -/
lemma central (n : ℕ) (hn : 16 ≤ n) (F H : ℂ → ℂ)
    (hH : ∀ z ∈ ball (1 : ℂ) (3 / 8), HasDerivAt H (hh n F z) z)
    (hc : ContinuousOn (hh n F) (ball (1 : ℂ) (3 / 8)))
    (hF : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ F z)
    (hM : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖F z‖ ≤ δ * n) :
    ∃ x : ℂ, ‖x - 1‖ ≤ 16 * δ ∧
      1 / 4 / Real.sqrt n * Real.exp (-n) * Real.exp (-(50 * δ * n)) ≤
        ‖H ((5 / 4 : ℝ) * x) - H ((3 / 4 : ℝ) * x)‖ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD1 : ∀ z ∈ closedBall (1 : ℂ) (3 / 8), ‖deriv F z‖ ≤ 8 * δ * n := fun z hz =>
    (norm_deriv_le_disc F (1 / 2) (3 / 8) (1 / 8) (δ * n) (by norm_num) (by norm_num) hF hM z
      hz).trans_eq (by ring)
  have hDd : ∀ z ∈ closedBall (1 : ℂ) (3 / 8), DifferentiableAt ℂ (deriv F) z := by
    have han : AnalyticOnNhd ℂ F (closedBall (1 : ℂ) (3 / 8)) := by
      intro z hz
      refine DifferentiableOn.analyticAt (s := ball (1 : ℂ) (1 / 2)) (fun w hw =>
        (hF w (ball_subset_closedBall hw)).differentiableWithinAt) (isOpen_ball.mem_nhds ?_)
      exact closedBall_subset_ball (by norm_num) hz
    exact fun z hz => (han.deriv z hz).differentiableAt
  have hD2 : ∀ z ∈ closedBall (1 : ℂ) (5 / 16), ‖deriv (deriv F) z‖ ≤ 128 * δ * n := fun z hz =>
    (norm_deriv_le_disc (deriv F) (3 / 8) (5 / 16) (1 / 16) (8 * δ * n) (by norm_num) (by norm_num)
      hDd hD1 z hz).trans_eq (by ring)
  have hlip : ∀ x ∈ closedBall (1 : ℂ) (5 / 16), ∀ y ∈ closedBall (1 : ℂ) (5 / 16),
      ‖deriv F x - deriv F y‖ ≤ 128 * δ * n * ‖x - y‖ := fun x hx y hy =>
    (convex_closedBall (1 : ℂ) (5 / 16)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hDd z (closedBall_subset_closedBall (by norm_num) hz)) hD2 hy hx
  have hsub : closedBall (1 : ℂ) (1 / 16) ⊆ closedBall (1 : ℂ) (5 / 16) :=
    closedBall_subset_closedBall (by norm_num)
  obtain ⟨x, hx, hcrit⟩ := saddle n (by omega) F
    (fun z hz => hD1 z (closedBall_subset_closedBall (by norm_num) hz))
    (fun a ha b hb => hlip a (hsub ha) b (hsub hb))
  refine ⟨x, hx, ?_⟩
  have h16 : (16 : ℝ) * δ ≤ 1 / 100 := by rw [δ]; norm_num
  have hxlo : 1 - 16 * δ ≤ ‖x‖ := by
    have := norm_sub_norm_le (1 : ℂ) x
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hxhi : ‖x‖ ≤ 1 + 16 * δ := by
    have := norm_sub_norm_le x 1
    rw [norm_one] at this
    linarith
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hxlo
    linarith
  have hray : ∀ u ∈ Icc (3 / 4 : ℝ) (5 / 4), x * u ∈ closedBall (1 : ℂ) (5 / 16) ∧ 0 < u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := by linarith [hu.1]
    refine ⟨?_, hu0⟩
    rw [mem_closedBall, dist_eq_norm]
    have e : x * u - 1 = (x - 1) * u + ((u - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hu0.le,
      Real.norm_eq_abs]
    have h1 : |u - 1| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h2 := mul_le_mul hx hu.2 hu0.le (by rw [δ]; norm_num)
    linarith
  have hray8 : ∀ u ∈ Icc (3 / 4 : ℝ) (5 / 4), x * u ∈ ball (1 : ℂ) (3 / 8) := fun u hu =>
    closedBall_subset_ball (by norm_num) (hray u hu).1
  set E : ℝ → ℂ := fun u => F (x * u) - F x - n * (x - 1) * (u - 1) with hE
  have hE1 : E 1 = 0 := by simp [hE]
  have hEd : ∀ u ∈ Icc (3 / 4 : ℝ) (5 / 4),
      HasDerivAt E (x * (deriv F (x * u) - deriv F x)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => x * (u : ℂ)) x u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_mul x
    have h2 : HasDerivAt F (deriv F (x * u)) (x * u) :=
      (hF _ (closedBall_subset_closedBall (by norm_num) (hray u hu).1)).hasDerivAt
    have h3 : HasDerivAt (fun u : ℝ => (n : ℂ) * (x - 1) * ((u : ℂ) - 1)) (n * (x - 1)) u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.sub_const 1).const_mul ((n : ℂ) * (x - 1))
    have h4 := ((h2.comp u h1).sub_const (F x)).sub h3
    refine h4.congr_deriv ?_
    rw [← hcrit]; ring
  have hEb : ∀ u ∈ Icc (3 / 4 : ℝ) (5 / 4), ‖E u‖ ≤ 256 * δ * n * (u - 1) ^ 2 := by
    intro u hu
    have hI : uIcc 1 u ⊆ Icc (3 / 4 : ℝ) (5 / 4) :=
      uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hu
    have hbound : ∀ v ∈ uIcc 1 u, ‖x * (deriv F (x * v) - deriv F x)‖ ≤
        256 * δ * n * ‖u - 1‖ := by
      intro v hv
      have hv1 : ‖v - 1‖ ≤ ‖u - 1‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_sub_left_of_mem_uIcc hv
      have hx5 : x ∈ closedBall (1 : ℂ) (5 / 16) := by
        rw [mem_closedBall, dist_eq_norm]; exact hx.trans (by linarith)
      have h1 := hlip _ (hray v (hI hv)).1 x hx5
      have e : x * v - x = x * ((v - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [e, norm_mul x, Complex.norm_real] at h1
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans ?_
      have h2 : ‖x‖ * ‖x‖ ≤ 2 := by
        have h3 : ‖x‖ ≤ 101 / 100 := by linarith
        nlinarith [norm_nonneg x]
      have h4 : (0 : ℝ) ≤ 128 * δ * n := by rw [δ]; positivity
      have h5 := mul_le_mul h2 hv1 (norm_nonneg _) two_pos.le
      have h6 := mul_le_mul_of_nonneg_left h5 h4
      linarith
    have h1 := (convex_uIcc (1 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hEd v (hI hv)).hasDerivWithinAt) hbound left_mem_uIcc right_mem_uIcc
    rw [hE1, sub_zero] at h1
    refine h1.trans_eq ?_
    rw [mul_assoc (256 * δ * (n : ℝ)), ← sq, Real.norm_eq_abs, sq_abs]
  have hEc : ContinuousOn E (Icc (3 / 4 : ℝ) (5 / 4)) := fun u hu =>
    (hEd u hu).continuousAt.continuousWithinAt
  set c : ℂ := Complex.exp (-(1 / 2) * Complex.log x + n * (Complex.log x - x) + F x) with hcdef
  have hpt : ∀ u ∈ Icc (3 / 4 : ℝ) (5 / 4),
      hh n F (x * u) = c * ((wt n u : ℂ) * Complex.exp (E u)) := by
    intro u hu
    have hu0 := (hray u hu).2
    have hlog : Complex.log (x * u) = Complex.log x + (Real.log u : ℂ) := by
      rw [mul_comm, Complex.log_ofReal_mul hu0 hx0, add_comm]
    unfold hh wt
    rw [hcdef, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, hlog]
    congr 1
    simp only [hE]
    push_cast
    ring
  have hseg := segment_eq _ H _ hH hc 0 x (3 / 4) (5 / 4) (fun u hu => by
    rw [uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4)] at hu
    rw [zero_add, mul_comm]; exact hray8 u hu)
  simp only [zero_add] at hseg
  have e2 : (∫ u in (3 / 4 : ℝ)..(5 / 4), hh n F (u * x) * x) =
      c * x * ∫ u in (3 / 4 : ℝ)..(5 / 4), (wt n u : ℂ) * Complex.exp (E u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4)] at hu
    change hh n F (u * x) * x = c * x * ((wt n u : ℂ) * Complex.exp (E u))
    rw [mul_comm (u : ℂ), hpt u hu]; ring
  rw [hseg, e2, norm_mul]
  have hlow := central_lower n hn E hEc hEb
  have hcx : Real.exp (-n) * Real.exp (-(50 * δ * n)) * (5 / 6) ≤ ‖c * x‖ := by
    have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hlogx : -(32 * δ) ≤ Real.log ‖x‖ := by
      have h1 := Real.one_sub_inv_le_log_of_pos hx0'
      have h2 : ‖x‖⁻¹ ≤ 1 + 32 * δ := by
        rw [inv_le_iff_one_le_mul₀ hx0']
        have h3 : (0 : ℝ) ≤ 1 + 32 * δ := by rw [δ]; norm_num
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hxlo h3)
        rw [δ]; norm_num
      linarith
    have hrex : x.re ≤ 1 + 16 * δ := (Complex.re_le_norm x).trans hxhi
    have hFx : -(δ * n) ≤ (F x).re := by
      have h1 := hM x (by rw [mem_closedBall, dist_eq_norm]; exact hx.trans (by linarith))
      have h2 := (abs_le.1 ((Complex.abs_re_le_norm (F x)).trans h1)).1
      linarith
    have hnc : ‖c‖ = Real.exp (-(1 / 2) * Real.log ‖x‖ + n * (Real.log ‖x‖ - x.re) + (F x).re) := by
      rw [hcdef, Complex.norm_exp]
      congr 1
      simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.log_re]
    have hcomb : ‖c‖ * ‖x‖ =
        Real.exp (1 / 2 * Real.log ‖x‖ + n * (Real.log ‖x‖ - x.re) + (F x).re) := by
      conv_lhs => arg 2; rw [← Real.exp_log hx0']
      rw [hnc, ← Real.exp_add]
      congr 1; ring
    rw [norm_mul, hcomb]
    have h56 : (5 / 6 : ℝ) ≤ Real.exp (-(16 * δ)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [δ]; norm_num
    refine (mul_le_mul_of_nonneg_left h56 (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h4 := mul_le_mul_of_nonneg_left
      (show -1 - 48 * δ ≤ Real.log ‖x‖ - x.re by linarith) hn0.le
    have h5 : (0 : ℝ) ≤ δ * n := by rw [δ]; positivity
    linarith
  refine le_trans ?_ (mul_le_mul hcx hlow (by positivity) (norm_nonneg _))
  have e3 : Real.exp (-n) * Real.exp (-(50 * δ * n)) * (5 / 6) * (3 / 10 / Real.sqrt n) =
      1 / 4 / Real.sqrt n * Real.exp (-n) * Real.exp (-(50 * δ * n)) := by ring
  exact e3.ge

/-- The majorant of the tail. -/
def maj (x : ℝ) : ℝ := x ^ (-(1 / 2) : ℝ) * (x + 1) * Real.exp (-x)

lemma maj_integrable : IntegrableOn maj (Ioi 0) := by
  have h1 := Real.GammaIntegral_convergent (s := 3 / 2) (by norm_num)
  have h2 := Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)
  refine IntegrableOn.congr_fun (h1.add h2) (fun x hx => ?_) measurableSet_Ioi
  have hx0 : (0 : ℝ) < x := hx
  simp only [Pi.add_apply, maj]
  have e : x ^ ((3 / 2 : ℝ) - 1) = x ^ (-(1 / 2) : ℝ) * x := by
    rw [← Real.rpow_add_one hx0.ne']; norm_num
  have e' : x ^ ((1 / 2 : ℝ) - 1) = x ^ (-(1 / 2) : ℝ) := by norm_num
  rw [e, e']; ring

/-- The part of the integral away from `1`. -/
lemma tail_le (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 < x) (h : x ≤ 3 / 4 ∨ 5 / 4 < x) :
    x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) * (1 + 1 / 1000 / x) ^ n ≤
      4 * Real.exp (-n) * Real.exp (-(n / 125)) * maj x := by
  set y : ℝ := x + 1 / 1000 with hy
  have hy0 : 0 < y := by positivity
  set q : ℝ := Real.exp (-1 - 1 / 100 + 1 / 1000) with hq
  have hyq : y * Real.exp (-x) ≤ q := by
    have hlog : Real.log y - y ≤ -1 - 1 / 100 := by
      refine log_sub_le hy0 ?_
      rcases h with h | h
      · left; rw [hy]; linarith
      · right; rw [hy]; linarith
    have e : y * Real.exp (-x) = Real.exp (Real.log y - x) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hy0]
    rw [e, hq, Real.exp_le_exp]
    rw [hy] at hlog ⊢
    linarith
  have e1 : x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) * (1 + 1 / 1000 / x) ^ n =
      x ^ (-(1 / 2) : ℝ) * (y * Real.exp (-x)) ^ n := by
    have h1 : x ^ ((n : ℝ) - 1 / 2) = x ^ (-(1 / 2) : ℝ) * x ^ n := by
      rw [show (n : ℝ) - 1 / 2 = -(1 / 2) + n by ring, Real.rpow_add hx, Real.rpow_natCast]
    have h2 : x * (1 + 1 / 1000 / x) = y := by rw [hy]; field_simp
    have h3 : Real.exp (-(n * x)) = Real.exp (-x) ^ n := by rw [← Real.exp_nat_mul]; ring_nf
    rw [h1, h3, ← h2, mul_pow, mul_pow]; ring
  have hqn : q ^ (n - 1) ≤ 4 * Real.exp (-n) * Real.exp (-(n / 125)) := by
    have h4 : Real.exp (101 / 100 - 1 / 1000) ≤ 4 := by
      refine (Real.exp_le_exp.2 (by norm_num : (101 / 100 - 1 / 1000 : ℝ) ≤ 1 + 1 / 100)).trans ?_
      rw [Real.exp_add]
      have h5 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 100) (by norm_num) (by norm_num)
      have h6 := mul_le_mul Real.exp_one_lt_three.le h5 (Real.exp_nonneg _) (by norm_num)
      norm_num at h6 ⊢
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)) (Real.exp_nonneg _))
    rw [hq, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
      Nat.cast_sub hn]
    have h7 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    push_cast
    linarith
  have h8 : (y * Real.exp (-x)) ^ n ≤ q ^ (n - 1) * ((x + 1) * Real.exp (-x)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) hyq _) ?_ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (by rw [hy]; linarith) (Real.exp_nonneg _)
  rw [e1]
  refine (mul_le_mul_of_nonneg_left (h8.trans (mul_le_mul_of_nonneg_right hqn (by positivity)))
    (Real.rpow_nonneg hx.le _)).trans_eq ?_
  unfold maj
  ring

lemma eventually_gap (C : ℝ) : ∀ᶠ n : ℕ in atTop,
    (6 : ℝ) * Real.exp (-(n / 200)) + C * (n + 1) * Real.exp (-(n / 140)) <
      1 / 4 / Real.sqrt n * Real.exp (-(50 * δ * n)) := by
  have hlim : Tendsto (fun x : ℝ => (6 + 2 * |C|) * (x ^ 2 * Real.exp (-(1 / 250) * x))) atTop
      (𝓝 ((6 + 2 * |C|) * 0)) := by
    refine Tendsto.const_mul _ ?_
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1 / 250) (by norm_num)
  rw [mul_zero] at hlim
  filter_upwards [(hlim.comp tendsto_natCast_atTop_atTop).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 4), eventually_ge_atTop 1] with n hn hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  simp only [Function.comp] at hn
  have hs : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left hn0.le]; nlinarith
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  set Y : ℝ := Real.exp (-(50 * δ * n)) with hY
  set Z : ℝ := Real.exp (-(1 / 250) * n) with hZ
  have h1 : Real.exp (-(n / 200)) ≤ Z * Y := by
    rw [hZ, hY, ← Real.exp_add, Real.exp_le_exp, δ]; linarith
  have h2 : Real.exp (-(n / 140)) ≤ Z * Y := by
    rw [hZ, hY, ← Real.exp_add, Real.exp_le_exp, δ]; linarith
  have hZ0 : 0 ≤ Z := Real.exp_nonneg _
  have hY0 : 0 < Y := Real.exp_pos _
  have h3 : C * (n + 1) * Real.exp (-(n / 140)) ≤ 2 * |C| * n * (Z * Y) := by
    have h4 : C * (n + 1) ≤ 2 * |C| * n := by
      have := mul_le_mul (le_abs_self C) (show (n : ℝ) + 1 ≤ 2 * n by linarith)
        (by positivity) (abs_nonneg C)
      refine le_trans ?_ (this.trans_eq (by ring))
      exact le_rfl
    exact mul_le_mul h4 h2 (Real.exp_nonneg _) (by positivity)
  have h5 : 6 * Real.exp (-(n / 200)) + C * (n + 1) * Real.exp (-(n / 140)) ≤
      (6 + 2 * |C|) * n * (Z * Y) := by
    have h6 : (6 : ℝ) * Real.exp (-(n / 200)) ≤ 6 * n * (Z * Y) := by
      refine mul_le_mul (by linarith) h1 (Real.exp_nonneg _) (by positivity)
    linarith
  refine h5.trans_lt ?_
  rw [← mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ hY0
  rw [lt_div_iff₀ hs0]
  have h7 : (6 + 2 * |C|) * n * Z * Real.sqrt n ≤ (6 + 2 * |C|) * ((n : ℝ) ^ 2 * Z) := by
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
    ring
  exact h7.trans_lt hn

/-- **The saddle point.** A function which is `exp F` near `1`, `F = o(n)` holomorphic, and at most
`(1 + 1/(1000x))^n` in size, has a non-zero Gamma integral. -/
theorem integral_ne_zero : ∀ᶠ n : ℕ in atTop, ∀ (g : ℝ → ℂ) (F : ℂ → ℂ),
    (∀ z ∈ closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ F z) →
    (∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖F z‖ ≤ δ * n) →
    (∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4), g x = Complex.exp (F x)) →
    (∀ x : ℝ, 0 < x → ‖g x‖ ≤ Real.exp (δ * n) * (n + 1) * (1 + 1 / 1000 / x) ^ n) →
    IntegrableOn (fun x : ℝ => ((x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) : ℝ) : ℂ) * g x)
      (Ioi 0) →
    (∫ x in Ioi (0 : ℝ), ((x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) : ℝ) : ℂ) * g x) ≠ 0 := by
  filter_upwards [eventually_gap (4 * ∫ x in Ioi (0 : ℝ), maj x), eventually_ge_atTop 16]
    with n hgap hn g F hF hM hg htail hint h0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h38 : ball (1 : ℂ) (3 / 8) ⊆ closedBall (1 : ℂ) (1 / 2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hslit : ∀ z ∈ ball (1 : ℂ) (3 / 8), z ∈ slitPlane := by
    intro z hz
    left
    rw [mem_ball, dist_eq_norm] at hz
    have := (Complex.abs_re_le_norm (z - 1)).trans hz.le
    rw [Complex.sub_re, Complex.one_re, abs_le] at this
    linarith [this.1]
  have hdiff : DifferentiableOn ℂ (hh n F) (ball (1 : ℂ) (3 / 8)) := by
    intro z hz
    have h1 : DifferentiableAt ℂ Complex.log z :=
      (Complex.hasDerivAt_log (hslit z hz)).differentiableAt
    have h2 := hF z (h38 hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold hh
    fun_prop
  obtain ⟨H, hH⟩ := hdiff.isExactOn_ball
  have hc := hdiff.continuousOn
  set I : ℝ → ℂ := fun x => ((x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) : ℝ) : ℂ) * g x with hI
  have hle : (3 / 4 : ℝ) ≤ 5 / 4 := by norm_num
  -- the real segment
  have hreal : H ((5 / 4 : ℝ) : ℂ) - H ((3 / 4 : ℝ) : ℂ) = ∫ x in (3 / 4 : ℝ)..(5 / 4), I x := by
    have hmem : ∀ s ∈ uIcc (3 / 4 : ℝ) (5 / 4), (0 : ℂ) + (s : ℂ) * 1 ∈ ball (1 : ℂ) (3 / 8) := by
      intro s hs
      rw [uIcc_of_le hle] at hs
      rw [zero_add, mul_one, mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have h1 := segment_eq _ H _ hH hc 0 1 (3 / 4) (5 / 4) hmem
    simp only [zero_add, mul_one] at h1
    rw [h1]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hle] at hx
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    simp only [hI, hh]
    rw [hg x hx, Real.rpow_def_of_pos hx0, ← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.ofReal_log hx0.le]
    congr 1
    push_cast
    ring
  -- the tail
  have hsplit : (∫ x in Ioi (0 : ℝ), I x) =
      (∫ x in (3 / 4 : ℝ)..(5 / 4), I x) + ∫ x in Ioi (0 : ℝ) \ Ioc (3 / 4) (5 / 4), I x := by
    have hsub : Ioc (3 / 4 : ℝ) (5 / 4) ⊆ Ioi 0 := fun x hx =>
      lt_trans (by norm_num : (0 : ℝ) < 3 / 4) hx.1
    rw [intervalIntegral.integral_of_le hle, setIntegral_sdiff measurableSet_Ioc hint hsub]
    ring
  have htl : ‖∫ x in Ioi (0 : ℝ) \ Ioc (3 / 4) (5 / 4), I x‖ ≤
      (4 * ∫ x in Ioi (0 : ℝ), maj x) * (n + 1) * Real.exp (-(n / 125)) *
        (Real.exp (-n) * Real.exp (δ * n)) := by
    set A : ℝ := Real.exp (δ * n) * (n + 1) * (4 * Real.exp (-n) * Real.exp (-(n / 125))) with hA
    have hA0 : 0 ≤ A := by positivity
    have hmaj : IntegrableOn (fun x => A * maj x) (Ioi 0) := maj_integrable.const_mul A
    refine (norm_integral_le_of_norm_le (g := fun x => A * maj x)
      (hmaj.mono_set sdiff_subset) ?_).trans ?_
    · refine (ae_restrict_iff' (measurableSet_Ioi.diff measurableSet_Ioc)).2
        (Eventually.of_forall fun x hx => ?_)
      have hx0 : (0 : ℝ) < x := hx.1
      have hx' : x ≤ 3 / 4 ∨ 5 / 4 < x := by
        rcases le_or_gt x (3 / 4) with h | h
        · exact Or.inl h
        · exact Or.inr (not_le.1 fun h' => hx.2 ⟨h, h'⟩)
      have hw0 : 0 ≤ x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) := by positivity
      simp only [hI]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
      refine (mul_le_mul_of_nonneg_left (htail x hx0) hw0).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (tail_le n (by omega) x hx0 hx')
        (show 0 ≤ Real.exp (δ * n) * (n + 1) by positivity)
      rw [hA]
      linear_combination h1
    · have hm0 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ A * maj x := by
        intro x hx
        have hx0 : (0 : ℝ) < x := hx
        unfold maj
        positivity
      refine (setIntegral_mono_set hmaj ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall hm0)) (ae_of_all _ fun _ => And.left)).trans_eq ?_
      rw [integral_const_mul, hA]
      ring
  -- assembly
  obtain ⟨x, hx, hlow⟩ := central n hn F H hH hc hF hM
  have h5 := connector n F H hH hc hM x hx (5 / 4) (Or.inr rfl)
  have h3 := connector n F H hH hc hM x hx (3 / 4) (Or.inl rfl)
  have hrel : H ((5 / 4 : ℝ) * x) - H ((3 / 4 : ℝ) * x) =
      (H ((5 / 4 : ℝ) * x) - H ((5 / 4 : ℝ) : ℂ)) - (H ((3 / 4 : ℝ) * x) - H ((3 / 4 : ℝ) : ℂ)) -
        ∫ x in Ioi (0 : ℝ) \ Ioc (3 / 4) (5 / 4), I x := by
    have h6 : (∫ x in Ioi (0 : ℝ), I x) = 0 := h0
    rw [hsplit, ← hreal] at h6
    linear_combination h6
  rw [hrel] at hlow
  have htri := hlow.trans ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
  have hfin := htri.trans (add_le_add (add_le_add h5 h3) htl)
  have hC0 : 0 ≤ 4 * ∫ x in Ioi (0 : ℝ), maj x := by
    refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    unfold maj
    positivity
  set C : ℝ := 4 * ∫ x in Ioi (0 : ℝ), maj x with hC
  have hdn : Real.exp (-(n / 125)) * Real.exp (δ * n) ≤ Real.exp (-(n / 140)) := by
    rw [← Real.exp_add, Real.exp_le_exp, δ]
    have : (0 : ℝ) ≤ n := hn0.le
    linarith
  have htail2 : C * (n + 1) * Real.exp (-(n / 125)) * (Real.exp (-n) * Real.exp (δ * n)) ≤
      Real.exp (-n) * (C * (n + 1) * Real.exp (-(n / 140))) := by
    have h1 := mul_le_mul_of_nonneg_left hdn
      (show 0 ≤ Real.exp (-(n : ℝ)) * (C * (n + 1)) by positivity)
    linear_combination h1
  have hgap' := mul_lt_mul_of_pos_left hgap (Real.exp_pos (-(n : ℝ)))
  have h9 := hfin.trans (add_le_add le_rfl htail2)
  refine absurd hgap' (not_lt.2 ?_)
  linear_combination h9

end

end OneFactorizations.Saddle
