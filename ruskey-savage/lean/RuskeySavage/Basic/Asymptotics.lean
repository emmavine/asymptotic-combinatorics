module

public import RuskeySavage.Foundations

@[expose] public section

/-!
# Comparison of powers of `n`
-/

namespace Combined

open Filter Topology

/-- `n^α ≤ c n^β` for `n` large, if `α < β` and `c > 0`. -/
theorem eventually_rpow_le {c α β : ℝ} (hc : 0 < c) (h : α < β) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α ≤ c * (n : ℝ) ^ β := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (β - α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop c⁻¹, eventually_ge_atTop 1] with n hn h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have e : (n : ℝ) ^ β = (n : ℝ) ^ (β - α) * (n : ℝ) ^ α := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  rw [e, ← mul_assoc]
  have : 1 ≤ c * (n : ℝ) ^ (β - α) := by
    calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hn hc.le
  exact le_mul_of_one_le_left (Real.rpow_nonneg hn0.le _) this

/-- Version `∃ n₀, ∀ n ≥ n₀`. -/
theorem exists_forall_ge {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) : ∃ n₀, ∀ n ≥ n₀, p n :=
  eventually_atTop.1 h

end Combined
