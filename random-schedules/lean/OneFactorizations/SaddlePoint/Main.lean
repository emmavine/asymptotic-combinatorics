module

public import OneFactorizations.ColourNorm.ZeroReduction
public import OneFactorizations.SaddlePoint.Gamma
public import OneFactorizations.SaddlePoint.Saddle

@[expose] public section

/-!
# Non-vanishing of `W` from the zero-free disc of the all-matchings polynomial
-/

namespace OneFactorizations

open Finset Filter Polynomial MeasureTheory Set Metric OneFactorizations.Common
open scoped Classical Topology

noncomputable section

lemma iteratedDeriv_eval (q : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun z => q.eval z) = fun z => (derivative^[k] q).eval z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

/-- Cauchy's estimate for the coefficients of a polynomial. -/
lemma norm_coeff_le (q : ℂ[X]) (k : ℕ) (ρ M : ℝ) (hρ : 0 < ρ)
    (h : ∀ z ∈ sphere (0 : ℂ) ρ, ‖q.eval z‖ ≤ M) : ‖q.coeff k‖ ≤ M / ρ ^ k := by
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := ρ) (C := M)
    (f := fun z => q.eval z) k hρ q.differentiable.diffContOnCl h
  have h2 : iteratedDeriv k (fun z => q.eval z) 0 = (k.factorial : ℂ) * q.coeff k := by
    rw [iteratedDeriv_eval]
    change (derivative^[k] q).eval 0 = _
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul]
  rw [h2, norm_mul, Complex.norm_natCast, mul_div_assoc] at h1
  exact le_of_mul_le_mul_left h1 (by exact_mod_cast k.factorial_pos)

theorem zeroFreeDisc_of_rook (h : RookDisc) : ZeroFreeDisc := by
  obtain ⟨η, hη, h⟩ := h
  have hη2 : 0 < η / 2 := by positivity
  refine ⟨η / 2, hη2, ?_⟩
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ (η / 2)) atTop atTop :=
    (tendsto_rpow_atTop hη2).comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  filter_upwards [h (Saddle.δ / 2) (by rw [Saddle.δ]; norm_num), hlim.eventually_ge_atTop 1000,
    Saddle.integral_ne_zero, eventually_gt_atTop 0] with n hn hbig hsad hn0 j hj hjd G hG hNB t ht
  obtain ⟨f, hf, hR⟩ := hn j hj hjd G hG hNB
  set ρ : ℝ := (j : ℝ) ^ (η / 2) with hρ
  have hρ1 : 1000 ≤ ρ :=
    hbig.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hη2.le)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ1
  have hsq : (j : ℝ) ^ η = ρ * ρ := by
    rw [hρ, ← Real.rpow_add' (Nat.cast_nonneg _) (by linarith : η / 2 + η / 2 ≠ 0), add_halves]
  rw [hsq] at hf hR
  have hδn : Saddle.δ / 2 * ((2 * n : ℕ) : ℝ) = Saddle.δ * n := by push_cast; ring
  rw [hδn] at hR
  set R := rookPoly G (pdens n j) with hRdef
  set g : ℝ → ℂ := fun x => aeval (t / x) R with hg
  -- the points `t / z`, `z` near `1`, are in the disc
  have hin : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖t / z‖ ≤ ρ * ρ ∧ z ≠ 0 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at h1
    have h2 : 1 / 2 ≤ ‖z‖ := by linarith
    have hz0 : 0 < ‖z‖ := by linarith
    refine ⟨?_, norm_pos_iff.1 hz0⟩
    rw [norm_div, div_le_iff₀ hz0]
    have h3 := mul_le_mul_of_nonneg_right hρ1 hρ0.le
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ρ * ρ by positivity)
    linarith
  -- size of the coefficients
  set q : ℂ[X] := R.map (algebraMap ℝ ℂ) with hq
  have hqa : ∀ z : ℂ, q.eval z = aeval z R := fun z => by rw [hq, eval_map, aeval_def]
  have hco : ∀ k, ‖(R.coeff k : ℂ)‖ ≤ Real.exp (Saddle.δ * n) / (ρ * ρ) ^ k := by
    intro k
    have e : (R.coeff k : ℂ) = q.coeff k := by rw [hq, coeff_map]; rfl
    rw [e]
    refine norm_coeff_le q k _ _ (by positivity) fun z hz => ?_
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨h1, h2⟩ := hR z hz.le
    rw [hqa, h1, Complex.norm_exp, Real.exp_le_exp]
    exact (Complex.re_le_norm _).trans h2
  have htail : ∀ x : ℝ, 0 < x →
      ‖g x‖ ≤ Real.exp (Saddle.δ * n) * (n + 1) * (1 + 1 / 1000 / x) ^ n := by
    intro x hx
    have hdR : R.natDegree < n + 1 := by
      have := natDegree_rookPoly_le G (pdens n j)
      rw [hRdef]; omega
    have hterm : ∀ k ∈ range (n + 1), ‖R.coeff k • (t / x) ^ k‖ ≤
        Real.exp (Saddle.δ * n) * (1 + 1 / 1000 / x) ^ n := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h1 : ‖t / x‖ / (ρ * ρ) ≤ 1 / 1000 / x := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, div_right_comm]
        refine div_le_div_of_nonneg_right ?_ hx.le
        rw [div_le_iff₀ (by positivity)]
        have h2 := mul_le_mul_of_nonneg_right hρ1 hρ0.le
        linarith
      have h3 : (‖t / x‖ / (ρ * ρ)) ^ k ≤ (1 + 1 / 1000 / x) ^ n := by
        have h4 : (0 : ℝ) ≤ 1 / 1000 / x := by positivity
        refine (pow_le_pow_left₀ (by positivity) (h1.trans (le_add_of_nonneg_left zero_le_one)) k).trans ?_
        exact pow_le_pow_right₀ (le_add_of_nonneg_right h4) (Nat.le_of_lt_succ hk)
      rw [Complex.real_smul, norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_right (hco k) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
      exact mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
    simp only [hg]
    rw [aeval_eq_sum_range' hdR]
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨hint, hid⟩ := gamma_identity hn0 G (pdens n j) t
  have hne := hsad g (fun z => f (t / z))
    (fun z hz => by
      obtain ⟨h1, h2⟩ := hin z hz
      exact (hf _ h1).comp z ((differentiableAt_const t).div differentiableAt_id h2))
    (fun z hz => (hR _ (hin z hz).1).2)
    (fun x hx => by
      have hx' : (x : ℂ) ∈ closedBall (1 : ℂ) (1 / 2) := by
        rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hx.1, hx.2]
      exact (hR _ (hin _ hx').1).1)
    htail hint
  intro h0
  apply hne
  exact hid.trans (by rw [h0, mul_zero])

/-- `StepZeroFree` from `RookDisc`. -/
theorem stepZeroFree_of_rook (h : RookDisc) : StepZeroFree :=
  zeroFree_of_disc (zeroFreeDisc_of_rook h)

end

end OneFactorizations

