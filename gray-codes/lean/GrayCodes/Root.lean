module

public import GrayCodes.MainTheorem

@[expose] public section

/-!
# The `2^n`-th root of the number of cycles

From the logarithmic estimate to the root of order equal to the number of vertices. Positivity is checked separately, since
`Real.log 0 = 0` in Lean.
-/

open Filter Topology Real

namespace GrayCodes

open CycleLists Splicing

/-- The reflected list closes into a cycle from dimension two on. -/
theorem grayL_cycle (n : ℕ) (hn : 2 ≤ n) : IsCycOn (Q n) Set.univ (grayL n) := by
  refine ⟨grayL_nodup n, fun v => iff_of_true (mem_grayL n v) trivial, ?_, ?_⟩
  · rw [List.isChain_append]
    refine ⟨grayL_chain n, ?_, ?_⟩
    · cases grayL n <;> simp
    · cases n with
      | zero => omega
      | succ k =>
        have hne : grayL k ≠ [] := by
          intro h
          have ht := grayL_length k
          rw [h, List.length_nil] at ht
          exact (show 0 < 2 ^ k from by positivity).ne ht
        obtain ⟨a, l, ha⟩ := List.exists_cons_of_ne_nil hne
        intro x hx y hy
        rw [grayL, List.getLast?_append, List.getLast?_map, List.getLast?_reverse, ha] at hx
        simp [Option.mem_def] at hx
        simp [grayL, ha, Option.mem_def] at hy
        subst x y
        simp [Q_adj_cb]
  · rw [grayL_length]
    exact le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn)

theorem H_pos (n : ℕ) (hn : 2 ≤ n) : 0 < H n := by
  unfold H
  rw [Set.ncard_pos]
  exact ⟨_, grayL n, grayL_cycle n hn, rfl⟩

/-- Exact form of the normalized ratio, for any family of graphs. -/
theorem root_ratio_eq {h d v : ℝ} (hh : 0 < h) (hd : 0 < d) :
    exp 1 / d * h ^ (1 / v) = exp (log h / v - (log d - 1)) := by
  rw [Real.rpow_def_of_pos hh, Real.exp_sub, Real.exp_sub, Real.exp_log hd,
    show log h * (1 / v) = log h / v by ring]
  field_simp

theorem root_error {h d v ε : ℝ} (hh : 0 < h) (hd : 0 < d)
    (herr : |log h / v - (log d - 1)| ≤ ε) (hε : ε ≤ 1) :
    |h ^ (1 / v) - d / exp 1| ≤ d / exp 1 * (2 * ε) := by
  have he := (Real.abs_exp_sub_one_le (herr.trans hε)).trans
    (mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 2))
  rw [← root_ratio_eq hh hd] at he
  have heq : h ^ (1 / v) - d / exp 1 = d / exp 1 * (exp 1 / d * h ^ (1 / v) - 1) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < d / exp 1)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

/-- Transfer of the limit, for any counting function. -/
theorem root_ratio_tendsto {ι : Type*} {l : Filter ι} {h d v : ι → ℝ}
    (hh : ∀ᶠ i in l, 0 < h i) (hd : ∀ᶠ i in l, 0 < d i)
    (he : Tendsto (fun i => log (h i) / v i - (log (d i) - 1)) l (𝓝 0)) :
    Tendsto (fun i => exp 1 / d i * h i ^ (1 / v i)) l (𝓝 1) := by
  have ht := he.rexp
  rw [Real.exp_zero] at ht
  exact ht.congr' (by filter_upwards [hh, hd] with i hi hdi using (root_ratio_eq hi hdi).symm)

theorem log_rate_tendsto (K : ℝ) :
    Tendsto (fun n : ℕ => K * log n / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa [Function.comp_def, mul_div_assoc] using
    (ht.comp tendsto_natCast_atTop_atTop).const_mul K

theorem log_error_tendsto :
    Tendsto (fun n : ℕ => log (H n) / 2 ^ n - (log n - 1)) atTop (𝓝 0) := by
  obtain ⟨K, n₀, h⟩ := main_unconditional
  exact squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    rw [Real.norm_eq_abs]
    exact h n hn) (log_rate_tendsto K)

/-- Additive estimate for the root: `H_n^{1/2^n} = n/e + O(log n)`. -/
theorem root_additive :
    (fun n : ℕ => (H n : ℝ) ^ (1 / (2 : ℝ) ^ n) - n / exp 1)
      =O[atTop] (fun n : ℕ => log n) := by
  obtain ⟨K, n₀, h⟩ := main_unconditional
  refine Asymptotics.IsBigO.of_bound (2 * K / exp 1) ?_
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 2,
    (log_rate_tendsto K).eventually (gt_mem_nhds one_pos)] with n hn hn2 he
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl]
  refine (root_error (by exact_mod_cast H_pos n hn2) hn' (h n hn) (le_of_lt he)).trans_eq ?_
  field_simp

/-- `H_n^{1/2^n} ~ n/e`. -/
theorem gray_constant :
    Tendsto (fun n : ℕ => exp 1 / n * (H n : ℝ) ^ (1 / (2 : ℝ) ^ n)) atTop (𝓝 1) := by
  refine root_ratio_tendsto (v := fun n : ℕ => (2 : ℝ) ^ n) ?_ ?_ log_error_tendsto
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact_mod_cast H_pos n hn
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact_mod_cast hn

end GrayCodes
