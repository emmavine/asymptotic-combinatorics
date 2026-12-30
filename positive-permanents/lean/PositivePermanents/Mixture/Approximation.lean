module

public import PositivePermanents.Mixture.Identity
public import PositivePermanents.Mixture.Binomial
public import ArrayPermanents.Main

@[expose] public section

/-! A uniform estimate obtained by applying the partial diagonal formulas below the endpoint. -/

namespace PositivePermanents.Mixture

open Finset ArrayPermanents
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {w : Weights d n} {ρ C : ℝ}

def average (w : Weights d n) (ρ : ℝ) : ℝ :=
  ∑ k ∈ range n, binomial n ρ k * curve w ((k:ℝ)/n)

theorem partial_curves (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ w : Weights d n, Polystochastic w → ∀ k < n,
      |normalized w k - curve w ((k:ℝ)/n)| ≤ C / Real.sqrt ((n:ℝ)^(d-2)) := by
  by_cases he : d = 3
  · subst d
    obtain ⟨C,hC,N,hN,h⟩ := partial_three
    refine ⟨C,hC,N,hN,?_⟩
    intro n hn w hw k hk
    have hh : -(density w * ((k:ℝ)/n)^2)/2 = -(density w * (k:ℝ)^2)/(2*(n:ℝ)^2) := by
      ring
    simpa only [curve,if_true,hh,show 3-2 = (1:ℕ) by decide,pow_one] using h n hn w hw k hk
  obtain ⟨C,hC,N,hN,h⟩ := partial_higher (show 4 ≤ d by omega)
  exact ⟨C,hC,N,hN,fun n hn w hw k hk => by simpa [curve,he] using h n hn w hw k hk⟩

theorem average_error (hd : 0 < d) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1)
    (h : ∀ k < n, |normalized w k - curve w ((k:ℝ)/n)| ≤ C / Real.sqrt ((n:ℝ)^(d-2))) :
    |normalized (mix w ρ) n - ρ^n*normalized w n - average w ρ| ≤
      C*(1-ρ^n)/Real.sqrt ((n:ℝ)^(d-2)) := by
  rw [partial_identity hd w ρ le_rfl,sum_range_succ,binomial_last,add_sub_cancel_right,
    average,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (k : ℕ) (hk : k ∈ range n) :
      |binomial n ρ k*normalized w k - binomial n ρ k*curve w ((k:ℝ)/n)| ≤
        binomial n ρ k * (C / Real.sqrt ((n:ℝ)^(d-2))) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (binomial_nonneg hρ hr n k)]
    exact mul_le_mul_of_nonneg_left (h k (mem_range.mp hk)) (binomial_nonneg hρ hr n k)
  exact (sum_le_sum he).trans_eq (by rw [← sum_mul,binomial_partial]; ring)

end

end PositivePermanents.Mixture
