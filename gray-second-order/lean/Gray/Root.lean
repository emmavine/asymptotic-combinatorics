module

public import Gray.ConditionalTheorem
public import Gray.BregmanProof
public import Gray.Definitions
public import Gray.VdW.SourceBetheLower
public import Gray.VdW.SourceStableReindex

/-!
# From the logarithm of the number of cycles to its root
-/

@[expose] public section

open Filter Topology Real

namespace Gray3

open CycleLists Splicing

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

end Gray3
