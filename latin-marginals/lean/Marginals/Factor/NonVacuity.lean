module

public import Marginals.Factor.Main

@[expose] public section

/-! # The hypotheses of the theorem on one-factorizations are consistent, also far from the constant weight -/

namespace Marginals.Factor
open Finset

/-- `K_N` has one-factorizations for `N` even and large (consequence of the theorem applied to the constant weight). -/
theorem exists_factorization_even : ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → Nonempty (OneFactorization N) := by
  obtain ⟨κ, hκ, N₀, H⟩ := factorization_marginals_interior 1 one_pos
  obtain ⟨N₁, h1⟩ := hypotheses_consistent κ hκ
  refine ⟨max N₀ N₁, fun N hN he => ?_⟩
  obtain ⟨w, hw, hl, hu⟩ := h1 N (by omega)
  obtain ⟨p, -, hp, -⟩ := H N (by omega) he w hw.edge hw.vertex hl hu
  by_contra h
  rw [not_nonempty_iff] at h
  simp at hp

/-- For every `κ > 0` and every large even `N`, there is a weight which satisfies the hypotheses of `factorMainTheorem` with
`c = 1/2` and which has an entry at least half of the upper bound: `(1 - ε) / (N - 1) + ε 1[C e = j]`, where `C` is a
one-factorization and `ε = κ / (2 log N)`. -/
theorem hypotheses_consistent_large (κ : ℝ) (hκ : 0 < κ) : ∃ N₁ : ℕ, ∀ N ≥ N₁, Even N →
    ∃ w : Edge N → Fin (N - 1) → ℝ, Admissible w ∧ (∀ e j, 1 / 2 / (N : ℝ) ≤ w e j) ∧
      (∀ e j, w e j ≤ κ / Real.log N) ∧ ∃ e j, κ / Real.log N / 2 ≤ w e j := by
  classical
  have h1 := ((isLittleO_log_rpow_atTop one_pos).bound (show 0 < κ / 4 by positivity)).natCast_atTop
  have h2 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max κ 1)
  obtain ⟨n₁, h⟩ := Filter.eventually_atTop.1 (h1.and h2)
  obtain ⟨n₂, hC⟩ := exists_factorization_even
  refine ⟨max (max n₁ n₂) 2, fun N hN he => ?_⟩
  obtain ⟨h3, h4⟩ := h N (by omega)
  simp only [Function.comp_apply, max_le_iff] at h4
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hlog : 0 < Real.log N := by linarith [h4.2]
  rw [Real.rpow_one, Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg hN0.le] at h3
  obtain ⟨C⟩ := hC N (by omega) he
  have hL := factorization_necessary (fun C' => if C' = C then (1 : ℝ) else 0) (by simp)
    (fun e j => if C.1 e = j then 1 else 0) (fun e j => by
      rw [sum_filter, sum_eq_single C (fun C' _ h => by simp [h]) (by simp)]; simp)
  have hc := factorization_hypotheses_const (N := N) (by omega)
  have hs : ∀ e : Edge N, ∑ _j : Fin (N - 1), 1 / ((N : ℝ) - 1) = 1 := hc.1
  have hv : ∀ (v : Fin N) (_j : Fin (N - 1)), ∑ e : Edge N with v ∈ e.1, 1 / ((N : ℝ) - 1) = 1 := hc.2.1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = κ / Real.log N / 2 := ⟨_, rfl⟩
  have h0 : 0 < ε := by rw [hε]; positivity
  have h5 : ε ≤ 1 / 2 := by
    rw [hε]
    have : κ / Real.log N ≤ 1 := (div_le_one hlog).2 h4.1
    linarith
  have h6 : 1 / ((N : ℝ) - 1) ≤ ε := by
    rw [hε, div_div, div_le_div_iff₀ hN1 (by positivity)]
    nlinarith
  have h7 : κ / Real.log N = ε + ε := by rw [hε]; ring
  have h8 : 0 < 1 / ((N : ℝ) - 1) := by positivity
  have h9 : 1 / 2 / (N : ℝ) ≤ 1 / 2 * (1 / ((N : ℝ) - 1)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hN1 (by linarith)) (by norm_num)
  have h10 : 1 / 2 * (1 / ((N : ℝ) - 1)) ≤ (1 - ε) * (1 / ((N : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) h8.le
  have h11 : (1 - ε) * (1 / ((N : ℝ) - 1)) ≤ 1 / ((N : ℝ) - 1) := mul_le_of_le_one_left h8.le (by linarith)
  have h12 : 0 ≤ (1 - ε) * (1 / ((N : ℝ) - 1)) := by linarith
  let e₀ : Edge N := ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  refine ⟨fun e j => (1 - ε) * (1 / ((N : ℝ) - 1)) + ε * if C.1 e = j then 1 else 0, ⟨fun e => ?_, fun v j => ?_⟩,
    fun e j => ?_, fun e j => ?_, e₀, C.1 e₀, ?_⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs e, hL.1 e]; ring
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hv v j, hL.2 v j]; ring
  · beta_reduce; split_ifs <;> linarith
  · beta_reduce; rw [h7]; split_ifs <;> linarith
  · beta_reduce; rw [if_pos rfl, ← hε]; linarith

end Marginals.Factor
