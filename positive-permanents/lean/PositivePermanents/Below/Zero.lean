module

public import PositivePermanents.Below.Estimate
public import ArrayPermanents.Extrema.Tail

@[expose] public section

/-! A necessary condition for a zero permanent. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Real

namespace Below

variable {d n : ℕ} {w : Weights d n} {u : Point d n} {σ : ℝ}

def ZeroCondition (d : ℕ) : Prop :=
  ∃ K : ℝ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : Weights d n, Polystochastic w → permanent w n = 0 →
      ∀ σ : ℝ, CenteredBound w σ → n*(1-σ) ≤ Real.log n + K

theorem zero (hd : 0 < d) (h : Spectral d) : ZeroCondition d := by
  obtain ⟨C,hC,N,hN,h⟩ := h
  obtain ⟨L,hL⟩ := exists_nat_gt (4*C)
  refine ⟨log (4*C),N+L,by omega,?_⟩
  intro n hn w hw hz σ hσ
  have hn' : 0 < n := by omega
  have hb : 4*C ≤ n := hL.le.trans (Nat.cast_le.mpr (by omega))
  have hh : C*(1/(n:ℝ)) ≤ 1/4 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he := h n (by omega) w hw σ hσ
  have hu := (Extrema.multiplier_range hw hd hn').1
  have hu' : 0 ≤ multiplier w := by linarith
  rw [show normalized w n = 0 by simp [normalized,hz],zero_sub,abs_neg,abs_of_nonneg hu',
    mul_add,neg_mul,exp_neg,← div_eq_mul_inv,← mul_div_assoc C (n:ℝ)] at he
  have hx : 1/4 ≤ C*n/exp (n*(1-σ)) := by linarith
  rw [div_le_div_iff₀ (by norm_num) (exp_pos _)] at hx
  rw [← log_mul (by positivity) (by positivity),le_log_iff_exp_le (by positivity)]
  linarith

end Below

end

end PositivePermanents
