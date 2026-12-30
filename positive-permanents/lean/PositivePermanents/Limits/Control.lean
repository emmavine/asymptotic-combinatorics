module

public import PositivePermanents.Effect.Minimum

@[expose] public section

/-! Passing from the maximal permanent to its noise window. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Noise Effect Filter Real
open scoped Topology

namespace Limits

variable {d n : ℕ} {δ : ℕ → ℝ} {L ε : ℝ}

def amount (δ : ℕ → ℝ) (n : ℕ) : ℝ := n * (1-δ n)^n

theorem nonneg (h : ∀ n, 0 ≤ δ n ∧ δ n ≤ 1) (n : ℕ) : 0 ≤ amount δ n :=
  mul_nonneg (Nat.cast_nonneg _) (endpoint (h n).1 (h n).2 n).1

theorem approximation (hd : 3 ≤ d) (h : ∀ n, 0 ≤ δ n ∧ δ n ≤ 1)
    (ht : Tendsto (amount δ) atTop (𝓝 L)) :
    Tendsto (fun n => worst d n (δ n) - target d n * L) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let B := |L| + 1
  have hb : 0 < 1+2*B := by unfold B; positivity
  let e := (ε/2)/(1+2*B)
  have he' : 0 < e := by unfold e; positivity
  have hl := Metric.tendsto_nhds.mp ht (min 1 (ε/2)) (by positivity)
  filter_upwards [Effect.uniform hd he',hl] with n hn hx
  rw [Real.dist_eq,sub_zero]
  rw [Real.dist_eq,lt_min_iff] at hx
  have hu : amount δ n ≤ B := by
    unfold B
    linarith [(abs_lt.mp hx.1).2,le_abs_self L]
  have ha := hn.total (h n).1 (h n).2
  change |worst d n (δ n) - target d n * amount δ n| ≤ e * (1+2*amount δ n) at ha
  have hh : e * (1+2*amount δ n) ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left (by linarith : 1+2*amount δ n ≤ 1+2*B) he'.le).trans_eq ?_
    exact div_mul_cancel₀ _ hb.ne'
  have hg : |target d n * amount δ n - target d n * L| < ε/2 := by
    obtain ⟨hl',hu'⟩ := target_range d n
    rw [← mul_sub,abs_mul,abs_of_nonneg (by linarith : 0 ≤ target d n)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hu') hx.2
  exact lt_of_le_of_lt (abs_sub_le _ (target d n * amount δ n) _) (by linarith)

end Limits

end

end PositivePermanents
