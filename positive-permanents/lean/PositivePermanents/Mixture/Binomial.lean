module

public import PositivePermanents.Mixture.Statement

@[expose] public section

/-! Binomial endpoint, variance, and a geometric upper bound without dividing by the missing mass. -/

namespace PositivePermanents.Mixture

open Finset ArrayPermanents
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n k : ℕ} {ρ : ℝ}

@[simp] theorem binomial_last (n : ℕ) (ρ : ℝ) : binomial n ρ n = ρ^n := by simp [binomial]

@[simp] theorem binomial_next (n : ℕ) (ρ : ℝ) : binomial n ρ (n+1) = 0 := by
  simp [binomial,Nat.choose_succ_self]

theorem binomial_nonneg (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) (n k : ℕ) :
    0 ≤ binomial n ρ k := by
  have hh : 0 ≤ 1-ρ := sub_nonneg.mpr hr
  unfold binomial
  positivity

theorem binomial_total (n : ℕ) (ρ : ℝ) : ∑ k ∈ range (n+1), binomial n ρ k = 1 := by
  have h : (ρ+(1-ρ))^n = 1 := by simp
  rw [← h,add_pow]
  exact sum_congr rfl fun k _ => by unfold binomial; ring

theorem binomial_partial (n : ℕ) (ρ : ℝ) : ∑ k ∈ range n, binomial n ρ k = 1-ρ^n := by
  have h := binomial_total n ρ
  rw [sum_range_succ,binomial_last] at h
  linarith

theorem binomial_step (ρ : ℝ) (hk : k ≤ n) :
    (1-ρ)*(k+1:ℝ)*binomial n ρ (k+1) = ρ*((n:ℝ)-k)*binomial n ρ k := by
  rcases hk.eq_or_lt with rfl | hl
  · simp
  have he : (n.choose (k+1):ℝ)*((k:ℝ)+1) = (n.choose k:ℝ)*((n:ℝ)-k) := by
    rw [← Nat.cast_sub hl.le]
    exact_mod_cast Nat.choose_succ_right_eq n k
  rw [binomial,binomial,pow_succ,show n-k = (n-(k+1))+1 by omega,pow_succ (1-ρ)]
  linear_combination (1-ρ) * ρ * ρ^k * (1-ρ)^(n-(k+1)) * he

def flux (n : ℕ) (ρ : ℝ) (k : ℕ) :=
  (1-ρ)*k*binomial n ρ k*((k:ℝ)-(n+1:ℝ)*ρ)

theorem flux_step (ρ : ℝ) (hk : k ≤ n) :
    flux n ρ k - flux n ρ (k+1) =
      binomial n ρ k * (((k:ℝ)-n*ρ)^2-n*ρ*(1-ρ)) := by
  rw [flux,flux,Nat.cast_succ,binomial_step ρ hk]
  ring

theorem variance (n : ℕ) (ρ : ℝ) :
    ∑ k ∈ range (n+1), binomial n ρ k * ((k:ℝ)-n*ρ)^2 = n*ρ*(1-ρ) := by
  have he : (∑ k ∈ range (n+1), binomial n ρ k * (((k:ℝ)-n*ρ)^2-n*ρ*(1-ρ))) = 0 := by
    rw [sum_congr rfl (fun k hk =>
      (flux_step ρ (Nat.lt_succ_iff.mp (mem_range.mp hk))).symm),sum_range_sub']
    simp [flux]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,binomial_total,one_mul] at he
  linarith only [he]

theorem endpoint_change (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) (n : ℕ) :
    n*ρ^n*(1-ρ) ≤ 1-ρ^n := by
  have h : (n:ℝ)*ρ^n ≤ ∑ j ∈ range n, ρ^j := by
    simpa using sum_le_sum (s:=range n) (fun j hj =>
      pow_le_pow_of_le_one hρ hr (mem_range.mp hj).le)
  exact (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hr)).trans_eq (by
    linarith only [geom_sum_mul ρ n])

theorem mass_monotone (hn : 0 < n) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) :
    ρ*(1-ρ) ≤ 1-ρ^n := by
  have hh : ρ^n ≤ ρ := by
    simpa using pow_le_pow_of_le_one hρ hr (show 1 ≤ n from hn)
  nlinarith

end

end PositivePermanents.Mixture
