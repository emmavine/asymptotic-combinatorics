module

public import NearTransversals.RootFilter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Estimates for sums of complete homogeneous layers, using a finite filter. -/

namespace NearTransversals

open Finset Real

noncomputable section

variable {ι : Type*} {n : ℕ} {s : Finset ι} {d : ι → ℕ} {a : ι → ℂ}
    {M r q : ℝ}

theorem one_degree (hd : ∀ i ∈ s, d i ≤ n)
    (hu : ∀ z : ℂ, ‖z‖ = exp r → ‖∑ i ∈ s, z^(d i) * a i‖ ≤ M)
    (k : ℕ) (hk : k ≤ n) :
    ‖∑ i ∈ s with d i = k, a i‖ ≤ M * exp (-(k*r)) := by
  let b (i : ι) := (exp r : ℂ)^(d i) * a i
  have hh (z : ℂ) (hz : ‖z‖ = 1) : ‖∑ i ∈ s, z^(d i) * b i‖ ≤ M := by
    have he : ‖z * (exp r:ℂ)‖ = exp r := by
      rw [norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    simpa only [mul_pow, mul_assoc, b] using hu _ he
  have hb := coefficient_bound s d b (fun i hi => Nat.lt_succ_of_le (hd i hi))
    (Nat.lt_succ_of_le hk) hh
  have he : ∑ i ∈ s with d i = k, b i = (exp r : ℂ)^k * ∑ i ∈ s with d i = k, a i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by unfold b; rw [(mem_filter.mp hi).2]
  rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (exp_pos _), ← exp_nat_mul, mul_comm] at hb
  rwa [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]

theorem degrees_bound (p : ℕ → Prop) [DecidablePred p]
    (hd : ∀ i ∈ s, d i ≤ n) (hm : 0 ≤ M)
    (hu : ∀ z : ℂ, ‖z‖ = exp r → ‖∑ i ∈ s, z^(d i) * a i‖ ≤ M)
    (hq : ∀ k ≤ n, p k → q ≤ k*r) :
    ‖∑ i ∈ s with p (d i), a i‖ ≤ (n + 1 : ℝ) * (M * exp (-q)) := by
  let t := (range (n+1)).filter p
  have ht : s.filter (fun i => d i ∈ t) = s.filter (fun i => p (d i)) := by
    apply filter_congr
    intro i hi
    simp [t, Nat.lt_succ_of_le (hd i hi)]
  rw [← ht, ← sum_fiberwise_eq_sum_filter s t d a]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ t, M * exp (-q) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk,hp⟩ := mem_filter.mp hk
      have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
      exact (one_degree hd hu k hk').trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (neg_le_neg (hq k hk' hp))) hm)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hc : t.card ≤ n+1 := (card_filter_le _ _).trans (card_range _).le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end

end NearTransversals
