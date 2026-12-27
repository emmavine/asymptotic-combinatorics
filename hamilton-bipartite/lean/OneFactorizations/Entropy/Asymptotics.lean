module

public import Mathlib

@[expose] public section

/-!
# Elementary asymptotics for the evaluation of the product
-/

namespace OneFactorizations.Entropy

open Finset Filter
open scoped Topology Nat

/-- The remainder in Stirling's formula. -/
noncomputable def stirR (m : ℕ) : ℝ :=
  Real.log m.factorial - (m * Real.log m - m + Real.log (2 * Real.pi * m) / 2)

theorem tendsto_stirR : Tendsto stirR atTop (𝓝 0) := by
  have h : Tendsto (fun m => Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi))
      atTop (𝓝 0) := by
    have := (Stirling.tendsto_stirlingSeq_sqrt_pi.log
      (Real.sqrt_pos.2 Real.pi_pos).ne').sub_const (Real.log (Real.sqrt Real.pi))
    rwa [sub_self] at this
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Stirling.log_stirlingSeq_formula, Real.log_sqrt Real.pi_pos.le]
  unfold stirR
  rw [Real.log_div hm'.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_mul (by positivity : (2 : ℝ) * Real.pi ≠ 0) hm'.ne',
    Real.log_mul (two_ne_zero) Real.pi_pos.ne', Real.log_mul two_ne_zero hm'.ne']
  ring

/-- `|x + x²/2 + log (1 - x)| ≤ 2 x³` for `0 ≤ x ≤ 1/2`. -/
theorem abs_log_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    |Real.log (1 - x) + x + x ^ 2 / 2| ≤ 2 * x ^ 3 := by
  have hx : |x| < 1 := by rw [abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 2
  rw [abs_of_nonneg h0] at h
  have e : (∑ i ∈ range 2, x ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - x) =
      Real.log (1 - x) + x + x ^ 2 / 2 := by
    rw [sum_range_succ, sum_range_one]
    norm_num
    ring
  rw [e] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h3 : 0 ≤ x ^ 3 := by positivity
  calc x ^ (2 + 1) = 2 * x ^ 3 * (1 / 2) := by ring
    _ ≤ 2 * x ^ 3 * (1 - x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem tendsto_nat_div_two (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat c

/-- The logarithmic terms of the main part. -/
theorem tendsto_logPart :
    Tendsto (fun n : ℕ => -((n : ℝ) ^ 2 - n) * Real.log (1 - 1 / n)
      + (2 * (n : ℝ) ^ 2 - n) * Real.log (1 - 1 / (2 * n)) + 1 / 4) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ => 6 / (n : ℝ)) ?_ (tendsto_nat_div_two 6)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 := abs_log_one_sub_le (x := 1 / (n : ℝ)) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) hn')
  have h2 := abs_log_one_sub_le (x := 1 / (2 * (n : ℝ))) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  set μ1 := Real.log (1 - 1 / n) + 1 / n + (1 / (n : ℝ)) ^ 2 / 2 with hμ1
  set μ2 := Real.log (1 - 1 / (2 * n)) + 1 / (2 * n) + (1 / (2 * (n : ℝ))) ^ 2 / 2 with hμ2
  have e : -((n : ℝ) ^ 2 - n) * Real.log (1 - 1 / n)
      + (2 * (n : ℝ) ^ 2 - n) * Real.log (1 - 1 / (2 * n)) + 1 / 4
      = -(3 / 8) / n - ((n : ℝ) ^ 2 - n) * μ1 + (2 * (n : ℝ) ^ 2 - n) * μ2 := by
    rw [show Real.log (1 - 1 / n) = μ1 - 1 / n - (1 / (n : ℝ)) ^ 2 / 2 by rw [hμ1]; ring,
      show Real.log (1 - 1 / (2 * n)) = μ2 - 1 / (2 * n) - (1 / (2 * (n : ℝ))) ^ 2 / 2 by
        rw [hμ2]; ring]
    field_simp
    ring
  rw [Real.norm_eq_abs, e]
  have ha : (0 : ℝ) ≤ (n : ℝ) ^ 2 - n := by nlinarith
  have hb : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 - n := by nlinarith
  have k1 : |((n : ℝ) ^ 2 - n) * μ1| ≤ 2 / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg ha]
    refine (mul_le_mul_of_nonneg_left h1 ha).trans ?_
    have : ((n : ℝ) ^ 2 - n) * (2 * (1 / n) ^ 3) = 2 / n - 2 / n ^ 2 := by
      field_simp
    rw [this]
    have : (0 : ℝ) ≤ 2 / n ^ 2 := by positivity
    linarith
  have k2 : |(2 * (n : ℝ) ^ 2 - n) * μ2| ≤ 1 / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg hb]
    refine (mul_le_mul_of_nonneg_left h2 hb).trans ?_
    have : (2 * (n : ℝ) ^ 2 - n) * (2 * (1 / (2 * n)) ^ 3) = (1 / 2) / n - (1 / 4) / n ^ 2 := by
      field_simp
      ring
    rw [this]
    have : (0 : ℝ) ≤ (1 / 4) / n ^ 2 := by positivity
    have : (1 / 2 : ℝ) / n ≤ 1 / n := by gcongr; norm_num
    linarith
  have k3 : |-(3 / 8 : ℝ) / n| ≤ 1 / (n : ℝ) := by
    rw [abs_div, abs_neg, abs_of_nonneg hn0.le]
    gcongr
    norm_num [abs_of_pos]
  have key := abs_add_le (-(3 / 8) / (n : ℝ) - ((n : ℝ) ^ 2 - n) * μ1)
    ((2 * (n : ℝ) ^ 2 - n) * μ2)
  have key2 := abs_sub (-(3 / 8) / (n : ℝ)) (((n : ℝ) ^ 2 - n) * μ1)
  have e6 : (6 : ℝ) / n = 1 / n + 2 / n + 1 / n + 2 / n := by ring
  have : (0 : ℝ) ≤ 2 / n := by positivity
  linarith

/-! ## The harmonic sum on `[n, 2n-1]` -/

/-- `∑_{j=n}^{2n-1} f j` telescopes when `f j = g j - g (j+1)`. -/
theorem sum_Icc_telescope (g : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Icc n (2 * n - 1), (g j - g (j + 1)) = g n - g (2 * n) := by
  have h : Icc n (2 * n - 1) = Ico n (2 * n) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [h]
  have := sum_Ico_sub g (show n ≤ 2 * n by omega)
  have h2 : ∑ j ∈ Ico n (2 * n), (g j - g (j + 1)) = -∑ j ∈ Ico n (2 * n), (g (j + 1) - g j) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [h2, this]; ring

theorem card_Icc_half {n : ℕ} (hn : 1 ≤ n) : (Icc n (2 * n - 1)).card = n := by
  rw [Nat.card_Icc]; omega

/-- One term of the harmonic sum against `log ((2j+1)/(2j-1))`. -/
theorem inv_bounds {j : ℝ} (hj : 1 ≤ j) :
    1 / j ≤ Real.log (2 * j + 1) - Real.log (2 * j - 1) ∧
      Real.log (2 * j + 1) - Real.log (2 * j - 1) ≤ 1 / j + 1 / (j * (4 * j ^ 2 - 1)) := by
  have h1 : 0 < 2 * j - 1 := by linarith
  have h2 : 0 < 2 * j + 1 := by linarith
  have h3 : 0 < 4 * j ^ 2 - 1 := by nlinarith
  have hj0 : 0 < j := by linarith
  rw [← Real.log_div h2.ne' h1.ne']
  constructor
  · have h := Real.le_log_one_add_of_nonneg (x := 2 / (2 * j - 1)) (by positivity)
    have e1 : 2 * (2 / (2 * j - 1)) / (2 / (2 * j - 1) + 2) = 1 / j := by
      have : 2 / (2 * j - 1) + 2 = 4 * j / (2 * j - 1) := by field_simp; ring
      rw [this]
      field_simp
      ring
    have e2 : 1 + 2 / (2 * j - 1) = (2 * j + 1) / (2 * j - 1) := by field_simp; ring
    rwa [e1, e2] at h
  · set y := (2 * j + 1) / (2 * j - 1) with hy
    have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ h1]; linarith
    have hy0 : 0 < y := by linarith
    have h := Real.self_le_sinh_iff.2 (Real.log_nonneg hy1)
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hy0] at h
    refine h.trans (le_of_eq ?_)
    rw [hy, inv_div, show 4 * j ^ 2 - 1 = (2 * j - 1) * (2 * j + 1) by ring]
    have h1' := h1.ne'
    have h2' := h2.ne'
    have hj' := hj0.ne'
    field_simp
    ring

/-- `H_n = ∑_{j=n}^{2n-1} 1/j`. -/
noncomputable def Hs (n : ℕ) : ℝ := ∑ j ∈ Icc n (2 * n - 1), 1 / (j : ℝ)

theorem Hs_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log (4 * n - 1) - Real.log (2 * n - 1) - 1 / (n : ℝ) ^ 2 ≤ Hs n ∧
      Hs n ≤ Real.log (4 * n - 1) - Real.log (2 * n - 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : ∑ j ∈ Icc n (2 * n - 1), (Real.log (2 * (j : ℝ) + 1) - Real.log (2 * (j : ℝ) - 1))
      = Real.log (4 * n - 1) - Real.log (2 * n - 1) := by
    have h := sum_Icc_telescope (fun j => -Real.log (2 * (j : ℝ) - 1)) hn
    have e : ∀ j : ℕ, 2 * ((j + 1 : ℕ) : ℝ) - 1 = 2 * (j : ℝ) + 1 := fun j => by push_cast; ring
    simp only [e] at h
    have e2 : 2 * ((2 * n : ℕ) : ℝ) - 1 = 4 * (n : ℝ) - 1 := by push_cast; ring
    rw [e2] at h
    rw [show Real.log (4 * n - 1) - Real.log (2 * n - 1)
      = -Real.log (2 * (n : ℝ) - 1) - -Real.log (4 * (n : ℝ) - 1) by ring, ← h]
    exact sum_congr rfl fun _ _ => by ring
  have hb : ∀ j ∈ Icc n (2 * n - 1), (1 : ℝ) ≤ j := fun j hj => by
    exact_mod_cast hn.trans (mem_Icc.1 hj).1
  constructor
  · have h : ∑ j ∈ Icc n (2 * n - 1), (Real.log (2 * (j : ℝ) + 1) - Real.log (2 * (j : ℝ) - 1))
        ≤ ∑ j ∈ Icc n (2 * n - 1), (1 / (j : ℝ) + 1 / (n : ℝ) ^ 3) := by
      refine sum_le_sum fun j hj => (inv_bounds (hb j hj)).2.trans ?_
      have hjn : (n : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
      have h1 : (n : ℝ) ^ 3 ≤ j * (4 * (j : ℝ) ^ 2 - 1) := by
        have : (n : ℝ) ^ 3 ≤ (j : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hjn 3
        have hj1 := hb j hj
        nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hj1) (show (0:ℝ) ≤ j by linarith)]
      have := one_div_le_one_div_of_le (by positivity) h1
      linarith
    rw [ht, sum_add_distrib, sum_const, card_Icc_half hn, nsmul_eq_mul] at h
    have e : (n : ℝ) * (1 / (n : ℝ) ^ 3) = 1 / (n : ℝ) ^ 2 := by
      field_simp
    rw [e] at h
    unfold Hs
    linarith
  · rw [← ht]
    exact sum_le_sum fun j hj => (inv_bounds (hb j hj)).1

theorem tendsto_Hs : Tendsto (fun n : ℕ => (n : ℝ) * (Hs n - Real.log 2)) atTop (𝓝 (1 / 4)) := by
  -- the model value
  have hmodel : Tendsto (fun n : ℕ => (n : ℝ) *
      (Real.log (4 * n - 1) - Real.log (2 * n - 1) - Real.log 2)) atTop (𝓝 (1 / 4)) := by
    have h := (Real.tendsto_mul_log_one_add_div_atTop (1 / 4)).comp
      (tendsto_atTop_add_const_right atTop (-(1 / 2 : ℝ)) tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ => Real.log (1 + (1 / 4) / ((n : ℝ) + -(1 / 2)))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) / ((n : ℝ) + -(1 / 2))) atTop (𝓝 0) :=
        (tendsto_atTop_add_const_right atTop (-(1 / 2 : ℝ))
          tendsto_natCast_atTop_atTop).const_div_atTop _
      have h4 := (h3.const_add 1).log (by norm_num)
      simpa using h4
    have h5 := h.add (h2.const_mul (1 / 2))
    rw [mul_zero, add_zero] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have a : (0 : ℝ) < 4 * n - 1 := by linarith
    have b : (0 : ℝ) < 2 * n - 1 := by linarith
    have c : (n : ℝ) + -(1 / 2) ≠ 0 := by intro h; linarith
    have e : 1 + (1 / 4) / ((n : ℝ) + -(1 / 2)) = (4 * n - 1) / (2 * (2 * n - 1)) := by
      rw [show (n : ℝ) + -(1 / 2) = (2 * n - 1) / 2 by ring]
      have b' := b.ne'
      field_simp
      ring
    simp only [Function.comp]
    rw [e, Real.log_div a.ne' (by positivity), Real.log_mul two_ne_zero b.ne']
    ring
  have hlow := hmodel.sub (tendsto_nat_div_two 1)
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hmodel ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h := mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Hs_bounds hn).1 (Real.log 2)) hn0.le
    refine le_trans (le_of_eq ?_) h
    field_simp
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Hs_bounds hn).2 (Real.log 2)) hn0.le

/-- `Q_n = ∑_{j=n}^{2n-1} 1/j²`. -/
noncomputable def Qs (n : ℕ) : ℝ := ∑ j ∈ Icc n (2 * n - 1), 1 / (j : ℝ) ^ 2

theorem tendsto_Qs : Tendsto (fun n : ℕ => (n : ℝ) * Qs n) atTop (𝓝 (1 / 2)) := by
  have hhi : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + 3 / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_nat_div_two 3).const_add (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h : ∑ j ∈ Icc n (2 * n - 1), (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) ≤ Qs n := by
      refine sum_le_sum fun j hj => ?_
      have hj0 : (0 : ℝ) < j := by
        exact_mod_cast (show 0 < j by have := (mem_Icc.1 hj).1; omega)
      have e : 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) = 1 / (j * (j + 1)) := by
        push_cast; field_simp; ring
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [sum_Icc_telescope (fun j => 1 / (j : ℝ)) (by omega)] at h
    have e : (n : ℝ) * (1 / (n : ℝ) - 1 / ((2 * n : ℕ) : ℝ)) = 1 / 2 := by
      push_cast; field_simp; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left h hn0.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h : Qs n ≤ ∑ j ∈ Icc n (2 * n - 1),
        (1 / ((j : ℝ) - 1) - 1 / (((j + 1 : ℕ) : ℝ) - 1)) := by
      refine sum_le_sum fun j hj => ?_
      have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hn.trans (mem_Icc.1 hj).1
      have h1 : (j : ℝ) - 1 ≠ 0 := by intro h; linarith
      have h0 : (j : ℝ) ≠ 0 := by intro h; linarith
      have e : 1 / ((j : ℝ) - 1) - 1 / (((j + 1 : ℕ) : ℝ) - 1) = 1 / ((j - 1) * j) := by
        push_cast; rw [add_sub_cancel_right]; field_simp; ring
      rw [e]
      exact one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) (by nlinarith)
    rw [sum_Icc_telescope (fun j => 1 / ((j : ℝ) - 1)) (by omega)] at h
    refine (mul_le_mul_of_nonneg_left h hn0.le).trans ?_
    have a : (0 : ℝ) < n - 1 := by linarith
    have b : (0 : ℝ) < 2 * n - 1 := by linarith
    have e : (n : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (((2 * n : ℕ) : ℝ) - 1))
        = 1 / 2 + (1 / (n - 1) - 1 / (2 * (2 * n - 1))) := by
      have e2 : ((2 * n : ℕ) : ℝ) - 1 = 2 * (n : ℝ) - 1 := by push_cast; ring
      have e3 : 1 / (2 * (2 * (n : ℝ) - 1)) = (1 / (2 * n - 1)) / 2 := by
        rw [div_div, mul_comm]
      have hs : 1 / ((n : ℝ) - 1) * (n - 1) = 1 := one_div_mul_cancel a.ne'
      have ht : 1 / (2 * (n : ℝ) - 1) * (2 * n - 1) = 1 := one_div_mul_cancel b.ne'
      rw [e2, e3]
      generalize 1 / ((n : ℝ) - 1) = u at hs ⊢
      generalize 1 / (2 * (n : ℝ) - 1) = t at ht ⊢
      linear_combination hs - (1 / 2 : ℝ) * ht
    rw [e]
    have k1 : 1 / ((n : ℝ) - 1) ≤ 2 / n := by
      rw [div_le_div_iff₀ a hn0]; linarith
    have k2 : 0 ≤ 1 / (2 * (2 * (n : ℝ) - 1)) := one_div_nonneg.2 (by linarith)
    have k3 : 0 ≤ 1 / (n : ℝ) := by positivity
    have e6 : (3 : ℝ) / n = 2 / n + 1 / n := by ring
    linarith

end OneFactorizations.Entropy
