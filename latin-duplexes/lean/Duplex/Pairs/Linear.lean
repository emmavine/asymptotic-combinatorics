module

public import Mathlib

@[expose] public section

/-!
# A linear differential equation for power series

If `2 E' = T E` and the coefficients of `T` are summable at the radius `r`, so are those of `E`.
-/

namespace Duplex.Pairs
open Finset
open scoped BigOperators Classical

noncomputable section

/-- Partial sums of a sequence with the recurrence `2 (h + 1) e (h + 1) ≤ ∑ t q e (h - q)`. -/
theorem growth (e t : ℕ → ℝ) (he : ∀ h, 0 ≤ e h) (ht : ∀ h, 0 ≤ t h) {r c : ℝ} (hr : 0 ≤ r) (h0 : e 0 ≤ 1)
    (hc : ∀ n, ∑ q ∈ range n, t q * r ^ q ≤ c)
    (rec : ∀ h : ℕ, 2 * ((h : ℝ) + 1) * e (h + 1) ≤ ∑ q ∈ range (h + 1), t q * e (h - q)) (n : ℕ) :
    ∑ h ∈ range n, e h * r ^ h ≤ Real.exp (c * r / 2) := by
  have c0 : 0 ≤ c := by simpa using hc 0
  rcases n with _ | n
  · simpa using (Real.exp_pos _).le
  let F : ℝ → ℝ := fun x => ∑ h ∈ range (n + 1), e h * x ^ h
  let F' : ℝ → ℝ := fun x => ∑ h ∈ range n, e (h + 1) * ((h + 1) * x ^ h)
  have dF (x : ℝ) : HasDerivAt F (F' x) x := by
    have a : HasDerivAt F (∑ h ∈ range (n + 1), e h * (h * x ^ (h - 1))) x :=
      HasDerivAt.fun_sum fun h _ => (hasDerivAt_pow h x).const_mul (e h)
    refine a.congr_deriv ?_
    rw [sum_range_succ']
    simp [F']
  have key (x : ℝ) (h0x : 0 ≤ x) (hx : x ≤ r) : F' x ≤ c / 2 * F x := by
    have b : 2 * F' x ≤ ∑ h ∈ range n, ∑ q ∈ range (h + 1), (t q * x ^ q) * (e (h - q) * x ^ (h - q)) := by
      rw [mul_sum]
      refine sum_le_sum fun h _ => ?_
      calc 2 * (e (h + 1) * ((h + 1) * x ^ h)) = (2 * ((h : ℝ) + 1) * e (h + 1)) * x ^ h := by ring
        _ ≤ (∑ q ∈ range (h + 1), t q * e (h - q)) * x ^ h := mul_le_mul_of_nonneg_right (rec h) (pow_nonneg h0x _)
        _ = _ := by
          rw [sum_mul]
          refine sum_congr rfl fun q hq => ?_
          have : x ^ h = x ^ q * x ^ (h - q) := by rw [← pow_add]; congr 1; have := mem_range.1 hq; omega
          rw [this]; ring
    have d : ∑ h ∈ range n, ∑ q ∈ range (h + 1), (t q * x ^ q) * (e (h - q) * x ^ (h - q)) ≤
        ∑ q ∈ range n, (t q * x ^ q) * F x := by
      rw [sum_range_diag_flip n fun q i => (t q * x ^ q) * (e i * x ^ i)]
      refine sum_le_sum fun q _ => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ht q) (pow_nonneg h0x _))
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun h _ _ =>
        mul_nonneg (he h) (pow_nonneg h0x _)
    have f : ∑ q ∈ range n, (t q * x ^ q) * F x ≤ c * F x := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ((sum_le_sum fun q _ => ?_).trans (hc n)) (sum_nonneg fun h _ =>
        mul_nonneg (he h) (pow_nonneg h0x _))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0x hx q) (ht q)
    linarith
  let G : ℝ → ℝ := fun x => F x * Real.exp (-(c / 2) * x)
  have dG (x : ℝ) : HasDerivAt G ((F' x - c / 2 * F x) * Real.exp (-(c / 2) * x)) x := by
    refine ((dF x).mul (((hasDerivAt_id x).const_mul (-(c / 2))).exp)).congr_deriv ?_
    simp only [id]; ring
  have anti : AntitoneOn G (Set.Icc 0 r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r) (fun x _ => (dG x).continuousAt.continuousWithinAt)
      (fun x _ => (dG x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(dG x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [key x hx.1.le hx.2.le]) (Real.exp_pos _).le
  have a := anti ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
  have z : G 0 = e 0 := by simp [G, F, sum_range_succ']
  rw [z] at a
  have b : F r = G r * Real.exp (c * r / 2) := by
    simp only [G]
    rw [mul_assoc, ← Real.exp_add, show -(c / 2) * r + c * r / 2 = 0 by ring, Real.exp_zero, mul_one]
  change F r ≤ _
  rw [b]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (a.trans h0)

/-- The same for the coefficients of a complex series with `2 E' = T E`. -/
theorem growth_series (E T : PowerSeries ℂ) (h : 2 * PowerSeries.derivative E = T * E)
    (h0 : PowerSeries.constantCoeff E = 1) {r c : ℝ} (hr : 0 ≤ r)
    (hc : ∀ n, ∑ q ∈ range n, ‖PowerSeries.coeff q T‖ * r ^ q ≤ c) (n : ℕ) :
    ∑ h ∈ range n, ‖PowerSeries.coeff h E‖ * r ^ h ≤ Real.exp (c * r / 2) := by
  refine growth _ (fun q => ‖PowerSeries.coeff q T‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hr ?_ hc
    (fun k => ?_) n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, norm_one]
  · have e := congrArg (PowerSeries.coeff k) h
    rw [two_mul, map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ fun i j => PowerSeries.coeff i T * PowerSeries.coeff j E] at e
    have l : 2 * ((k : ℝ) + 1) * ‖PowerSeries.coeff (k + 1) E‖ =
        ‖PowerSeries.coeff (k + 1) E * ((k : ℂ) + 1) + PowerSeries.coeff (k + 1) E * ((k : ℂ) + 1)‖ := by
      rw [← two_mul, norm_mul, norm_mul, show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; rw [Complex.norm_ofNat]; ring
    rw [l, e]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)

end

end Duplex.Pairs
