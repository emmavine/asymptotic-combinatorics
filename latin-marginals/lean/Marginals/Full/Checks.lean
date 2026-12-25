module

public import Marginals.Checks
public import Marginals.Full.Main

@[expose] public section

/-! # The hypotheses of the main theorem are consistent, also far from the constant array -/

namespace Marginals.Full
open Finset

/-- For every `κ > 0` and every large even `n`, the non-constant array `(1 ± 1/2) / n`, with signs given by a product of three
balanced signs, satisfies the hypotheses of `mainTheorem` with `c = 1/2`. -/
theorem hypotheses_consistent (κ : ℝ) (hκ : 0 < κ) : ∃ n₁ : ℕ, ∀ n ≥ n₁, Even n →
    ∃ w : Fin n → Fin n → Fin n → ℝ, Tristochastic w ∧ (∀ i j k, 1 / 2 / n ≤ w i j k) ∧
      (∀ i j k, w i j k ≤ κ / Real.log n) ∧ ∃ i j k k', w i j k ≠ w i j k' := by
  have h1 := ((isLittleO_log_rpow_atTop one_pos).bound (show 0 < κ / 2 by positivity)).natCast_atTop
  obtain ⟨n₁, h1⟩ := Filter.eventually_atTop.1 h1
  refine ⟨max n₁ 2, fun n hn he => ?_⟩
  have h2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h3 := h1 n (by omega)
  rw [Real.rpow_one, Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg hn0.le] at h3
  let s : Fin n → ℝ := fun i => (-1) ^ (i : ℕ)
  have hs : ∑ i, s i = 0 := by
    simp only [s]
    rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i), neg_one_geom_sum, if_pos he]
  have ha : ∀ i j k, |s i * s j * s k| = 1 := fun i j k => by simp [s, abs_mul]
  have hb : ∀ i j k, -1 ≤ s i * s j * s k ∧ s i * s j * s k ≤ 1 := fun i j k => abs_le.1 (ha i j k).le
  refine ⟨fun i j k => (1 + s i * s j * s k / 2) / n, ⟨fun i j => ?_, fun i k => ?_, fun j k => ?_⟩, fun i j k => ?_,
    fun i j k => ?_, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  · rw [← sum_div, sum_add_distrib, ← sum_div, ← mul_sum, hs]; simp [hn0.ne']
  · rw [← sum_div, sum_add_distrib, ← sum_div, ← sum_mul, ← mul_sum, hs]; simp [hn0.ne']
  · rw [← sum_div, sum_add_distrib, ← sum_div, ← sum_mul, ← sum_mul, hs]; simp [hn0.ne']
  · have := (hb i j k).1
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · have := (hb i j k).2
    refine (div_le_div_iff₀ hn0 hlog).2 ?_
    nlinarith
  · intro h
    have h4 := (div_left_inj' hn0.ne').1 h
    norm_num [s] at h4

/-- For every `κ > 0` and every large `n`, even or odd, there is an array which satisfies the hypotheses of `mainTheorem` with
`c = 1/2` and which has an entry at least half of the upper bound: `(1 - ε) / n + ε 1[i + j = k]` with `ε = κ / (2 log n)`. -/
theorem hypotheses_consistent_large (κ : ℝ) (hκ : 0 < κ) : ∃ n₁ : ℕ, ∀ n ≥ n₁,
    ∃ w : Fin n → Fin n → Fin n → ℝ, Tristochastic w ∧ (∀ i j k, 1 / 2 / n ≤ w i j k) ∧
      (∀ i j k, w i j k ≤ κ / Real.log n) ∧ ∃ i j k, κ / Real.log n / 2 ≤ w i j k := by
  classical
  have h1 := ((isLittleO_log_rpow_atTop one_pos).bound (show 0 < κ / 2 by positivity)).natCast_atTop
  have h2 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max κ 1)
  obtain ⟨n₁, h⟩ := Filter.eventually_atTop.1 (h1.and h2)
  refine ⟨max n₁ 1, fun n hn => ?_⟩
  obtain ⟨h3, h4⟩ := h n (by omega)
  simp only [Function.comp_apply, max_le_iff] at h4
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := by linarith [h4.2]
  rw [Real.rpow_one, Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg hn0.le] at h3
  obtain ⟨L⟩ := nonempty_latin n
  have hL := latin_necessary (fun L' => if L' = L then (1 : ℝ) else 0) (by simp)
    (fun i j k => if L.1 i j = k then 1 else 0) (fun i j k => by
      rw [sum_filter, sum_eq_single L (fun L' _ h => by simp [h]) (by simp)]; simp)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = κ / Real.log n / 2 := ⟨_, rfl⟩
  have h0 : 0 < ε := by rw [hε]; positivity
  have h5 : ε ≤ 1 / 2 := by
    rw [hε]
    have : κ / Real.log n ≤ 1 := (div_le_one hlog).2 h4.1
    linarith
  have h6 : 1 / (n : ℝ) ≤ ε := by
    rw [hε, div_div, div_le_div_iff₀ hn0 (by positivity)]
    linarith
  have h7 : κ / Real.log n = ε + ε := by rw [hε]; ring
  have hc : (n : ℝ) * ((1 - ε) / n) + ε * 1 = 1 := by field_simp; ring
  have h8 : 1 / 2 / (n : ℝ) ≤ (1 - ε) / n := div_le_div_of_nonneg_right (by linarith) hn0.le
  have h9 : (1 - ε) / n ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right (by linarith) hn0.le
  have h10 : 0 ≤ 1 / 2 / (n : ℝ) := by positivity
  refine ⟨fun i j k => (1 - ε) / n + ε * if L.1 i j = k then 1 else 0, ⟨fun i j => ?_, fun i k => ?_, fun j k => ?_⟩,
    fun i j k => ?_, fun i j k => ?_, ⟨0, by omega⟩, ⟨0, by omega⟩, L.1 ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
  · simp only [sum_add_distrib, ← mul_sum, hL.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; exact hc
  · simp only [sum_add_distrib, ← mul_sum, hL.2.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; exact hc
  · simp only [sum_add_distrib, ← mul_sum, hL.2.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; exact hc
  · beta_reduce; split_ifs <;> linarith
  · beta_reduce; rw [h7]; split_ifs <;> linarith
  · beta_reduce; rw [if_pos rfl, ← hε]; linarith

end Marginals.Full
