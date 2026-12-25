module

public import Mathlib

@[expose] public section

/-!
# Stirling's formula to order `1/n`

`log (n!/(√(2n) (n/e)^n)) = log √π + 1/(12 n) + o(1/n)`.
-/

namespace BoundedDegree

open Filter Topology Stirling Real

/-- The logarithm of the Stirling sequence, minus its limit. -/
noncomputable def stirErr (n : ℕ) : ℝ := Real.log (stirlingSeq n) - Real.log (√π)

lemma tendsto_log_stirlingSeq : Tendsto (fun n => Real.log (stirlingSeq n)) atTop (𝓝 (Real.log (√π))) :=
  tendsto_stirlingSeq_sqrt_pi.log (by positivity)

lemma stirErr_le {n : ℕ} (hn : 0 < n) : stirErr n ≤ 1 / (12 * n) := by
  -- `log s_{n+k} - 1/(12(n+k))` increases with `k`
  have hmono : Monotone fun k : ℕ => Real.log (stirlingSeq (n + k)) - 1 / (12 * ((n + k : ℕ) : ℝ)) := by
    refine monotone_nat_of_le_succ fun k => ?_
    have h := log_stirlingSeq_sdiff_le (n + k)
    have hpos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + k by omega)
    have hsplit : (1 : ℝ) / (12 * ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1))
        = 1 / (12 * ((n + k : ℕ) : ℝ)) - 1 / (12 * (((n + k : ℕ) : ℝ) + 1)) := by
      field_simp; ring
    have hc : ((n + (k + 1) : ℕ) : ℝ) = ((n + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hsplit] at h
    rw [hc, show n + (k + 1) = n + k + 1 by omega]
    linarith
  have hlim : Tendsto (fun k : ℕ => Real.log (stirlingSeq (n + k)) - 1 / (12 * ((n + k : ℕ) : ℝ))) atTop
      (𝓝 (Real.log (√π) - 0)) := by
    have hadd : Tendsto (fun k : ℕ => n + k) atTop atTop := by
      simpa [add_comm] using tendsto_add_atTop_nat n
    refine (tendsto_log_stirlingSeq.comp hadd).sub ?_
    have h12 : Tendsto (fun k : ℕ => 12 * ((n + k : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hadd).const_mul_atTop (by norm_num)
    simpa [one_div, Pi.inv_def] using h12.inv_tendsto_atTop
  have := hmono.ge_of_tendsto hlim 0
  simp only [Nat.add_zero, sub_zero] at this
  unfold stirErr
  linarith

lemma le_stirErr {n : ℕ} (hn : 0 < n) : 1 / (12 * ((n : ℝ) + 1 / 2)) ≤ stirErr n := by
  have hanti : Antitone fun k : ℕ =>
      Real.log (stirlingSeq (n + k)) - 1 / (12 * (((n + k : ℕ) : ℝ) + 1 / 2)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    obtain ⟨m, hm⟩ : ∃ m, n + k = m + 1 := ⟨n + k - 1, by omega⟩
    have h := log_stirlingSeq_sdiff_hasSum m
    have hfirst := h.summable.le_tsum 0 (fun j _ => by positivity)
    rw [h.tsum_eq] at hfirst
    rw [show n + (k + 1) = m + 2 by omega, hm]
    set x : ℝ := ((m + 1 : ℕ) : ℝ) with hx
    have hx0 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast Nat.succ_pos m
    have hc : ((m + 2 : ℕ) : ℝ) = x + 1 := by rw [hx]; push_cast; ring
    rw [hc]
    have hval : (1 : ℝ) / (2 * ((0 + 1 : ℕ) : ℝ) + 1) * ((1 / (2 * x + 1)) ^ 2) ^ (0 + 1)
        = 1 / (3 * (2 * x + 1) ^ 2) := by
      norm_num
      field_simp
    rw [hval] at hfirst
    have hkey : 1 / (12 * (x + 1 / 2)) - 1 / (12 * (x + 1 + 1 / 2)) ≤ 1 / (3 * (2 * x + 1) ^ 2) := by
      have e : 1 / (12 * (x + 1 / 2)) - 1 / (12 * (x + 1 + 1 / 2))
          = 1 / (3 * ((2 * x + 1) * (2 * x + 3))) := by
        have h1 : (0 : ℝ) < x + 1 / 2 := by linarith
        have h2 : (0 : ℝ) < x + 1 + 1 / 2 := by linarith
        have h3 : (0 : ℝ) < 2 * x + 1 := by linarith
        have h4 : (0 : ℝ) < 2 * x + 3 := by linarith
        field_simp
        ring
      rw [e]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith
  have hlim : Tendsto (fun k : ℕ =>
      Real.log (stirlingSeq (n + k)) - 1 / (12 * (((n + k : ℕ) : ℝ) + 1 / 2))) atTop
      (𝓝 (Real.log (√π) - 0)) := by
    have hadd : Tendsto (fun k : ℕ => n + k) atTop atTop := by
      simpa [add_comm] using tendsto_add_atTop_nat n
    refine (tendsto_log_stirlingSeq.comp hadd).sub ?_
    have h12 : Tendsto (fun k : ℕ => 12 * (((n + k : ℕ) : ℝ) + 1 / 2)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hadd)).const_mul_atTop
        (by norm_num)
    simpa [one_div, Pi.inv_def] using h12.inv_tendsto_atTop
  have := hanti.le_of_tendsto hlim 0
  simp only [Nat.add_zero, sub_zero] at this
  unfold stirErr
  linarith

/-- `n · (log s_n - log √π) → 1/12`. -/
lemma tendsto_mul_stirErr : Tendsto (fun n : ℕ => (n : ℝ) * stirErr n) atTop (𝓝 (1 / 12)) := by
  have hlow : Tendsto (fun n : ℕ => (n : ℝ) / (12 * ((n : ℝ) + 1 / 2))) atTop (𝓝 (1 / 12)) := by
    have h := (tendsto_natCast_div_add_atTop (1 / 2 : ℝ)).const_mul (1 / 12 : ℝ)
    rw [mul_one] at h
    refine h.congr fun n => ?_
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have := mul_le_mul_of_nonneg_left (le_stirErr hn) (Nat.cast_nonneg (α := ℝ) n)
    calc (n : ℝ) / (12 * ((n : ℝ) + 1 / 2)) = (n : ℝ) * (1 / (12 * ((n : ℝ) + 1 / 2))) := by ring
      _ ≤ _ := this
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_left (stirErr_le hn) hn'.le
    calc (n : ℝ) * stirErr n ≤ (n : ℝ) * (1 / (12 * n)) := this
      _ = 1 / 12 := by field_simp

/-- `log n!` in terms of `stirErr`. -/
lemma log_factorial_eq {n : ℕ} (hn : 0 < n) :
    Real.log n.factorial
      = Real.log (√π) + stirErr n + 1 / 2 * Real.log (2 * n) + n * (Real.log n - 1) := by
  have h := log_stirlingSeq_formula n
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Real.log_div hn' (Real.exp_ne_zero _), Real.log_exp] at h
  unfold stirErr
  linarith

end BoundedDegree
