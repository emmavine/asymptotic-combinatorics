module

public import RainbowMatchings.Euler.Moments

@[expose] public section

/-! Polynomial tests and the uniform Euler estimate for any family of real polynomials. -/

namespace RainbowMatchings.Euler

open Finset
open scoped BigOperators Classical

noncomputable section

variable {h L : ℕ} {C R : ℝ} {f w : ℕ → ℝ}

open Equation

lemma polynomial_test (p : Polynomial ℝ) (L : ℕ) (f : ℕ → ℝ) :
    moment L f (fun j => p.eval (j:ℝ)) =
      ∑ r ∈ range (p.natDegree+1), p.coeff r * moment L f (fun j => (j:ℝ)^r) := by
  simp only [moment, Polynomial.eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun j _ => by ring

/-- No degree bound on the test polynomial is needed. -/
theorem polynomial_error (p : Polynomial ℝ) (h : ℕ) (C : ℝ) (hc : 1 ≤ C) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {L : ℕ} {R : ℝ} {f w : ℕ → ℝ}, Orders.Data h L C R f w →
      |moment L f (fun j => p.eval (j:ℝ)) - eulerValue p (profile h w)| ≤ U * R := by
  choose T hT ht using moment_error h C hc
  refine ⟨∑ r ∈ range (p.natDegree+1), |p.coeff r| * T r,
    sum_nonneg fun r _ => mul_nonneg (abs_nonneg _) (hT r), ?_⟩
  intro L R f w d
  rw [polynomial_test, eulerValue, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht r d) (abs_nonneg _)

end

end RainbowMatchings.Euler

namespace RainbowMatchings

open Finset

/-- Approximate coefficient equations control all polynomial moments of the profile. -/
theorem euler_estimate : Orders.EulerEstimate := by
  intro P h C hc
  choose T hT ht using fun r => Euler.polynomial_error (P r) h C hc
  refine ⟨∑ r ∈ range (h+1), T r, sum_nonneg fun r _ => hT r, ?_⟩
  intro n L R f w hn d
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [Orders.testSum, expansion, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^r)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ hn')).trans (ht r d)

end RainbowMatchings
