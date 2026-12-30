module

public import PositivePermanents.Mixture.Binomial

@[expose] public section

/-! First absolute moment of a binomial variable with its endpoint removed. -/

namespace PositivePermanents.Mixture

open Finset ArrayPermanents
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ} {ρ : ℝ}

theorem pointwise_deviation (hn : 0 < n) (ρ : ℝ) (k : ℕ) :
    2*n*Real.sqrt n*|(k:ℝ)/n-ρ| ≤ ((k:ℝ)-n*ρ)^2+n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he : (n:ℝ)*|(k:ℝ)/n-ρ| = |(k:ℝ)-n*ρ| := by
    conv_lhs => lhs; rw [← abs_of_pos hp]
    rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hp.ne']
  have hs := sq_nonneg (|(k:ℝ)-n*ρ| - Real.sqrt n)
  rw [sub_sq,sq_abs,Real.sq_sqrt hp.le] at hs
  rw [show 2*n*Real.sqrt n*|(k:ℝ)/n-ρ| =
    2*((n:ℝ)*|(k:ℝ)/n-ρ|)*Real.sqrt n by ring,he]
  linarith

theorem absolute_moment (hn : 0 < n) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) :
    ∑ k ∈ range n, binomial n ρ k * |(k:ℝ)/n-ρ| ≤ (1-ρ^n)/Real.sqrt n := by
  have he (k : ℕ) :
      2*n*Real.sqrt n*(binomial n ρ k * |(k:ℝ)/n-ρ|) ≤
        binomial n ρ k * ((k:ℝ)-n*ρ)^2 + n*binomial n ρ k := by
    refine le_trans (le_of_eq ?_) (le_trans
      (mul_le_mul_of_nonneg_left (pointwise_deviation hn ρ k) (binomial_nonneg hρ hr n k))
      (le_of_eq ?_)) <;> ring
  have hs := sum_le_sum (s:=range n) (fun k _ => he k)
  rw [← mul_sum,sum_add_distrib,← mul_sum,binomial_partial] at hs
  have hv := variance n ρ
  rw [sum_range_succ] at hv
  have hz : 0 ≤ binomial n ρ n * ((n:ℝ)-n*ρ)^2 :=
    mul_nonneg (binomial_nonneg hρ hr _ _) (sq_nonneg _)
  have hp := mul_le_mul_of_nonneg_left (mass_monotone hn hρ hr) (Nat.cast_nonneg (α:=ℝ) n)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(n:ℝ))
  linarith only [hs,hv,hz,hp]

theorem endpoint_bound (hn : 0 < n) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) :
    ρ^n*(1-ρ) ≤ (1-ρ^n)/(n:ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [endpoint_change hρ hr n]

theorem sqrt_bound (hn : 0 < n) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) :
    (1-ρ^n)/(n:ℝ) ≤ (1-ρ^n)/Real.sqrt n := by
  have he : Real.sqrt n ≤ (n:ℝ) := by
    have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (pow_le_one₀ hρ hr)) (by positivity) he

end

end PositivePermanents.Mixture
