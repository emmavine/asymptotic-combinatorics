module

public import PositivePermanents.Limits.Control

@[expose] public section

/-! The exact criterion for uniform approximation. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Noise Effect Filter Real
open scoped Topology

namespace Limits

variable {d n : ℕ} {δ : ℕ → ℝ} {L ε : ℝ}

theorem upper (hd : 3 ≤ d) (h : ∀ n, 0 ≤ δ n ∧ δ n ≤ 1) :
    Tendsto (fun n => worst d n (δ n)) atTop (𝓝 0) ↔ Tendsto (amount δ) atTop (𝓝 0) := by
  constructor
  · intro hm
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let e := min (1/16) (ε/16)
    have h₀ : 0 < e := by unfold e; positivity
    have h₁ : e ≤ 1/16 := min_le_left _ _
    have h₂ : e ≤ ε/16 := min_le_right _ _
    filter_upwards [Effect.uniform hd h₀,hm.eventually (gt_mem_nhds
      (show 0 < ε/16 by positivity))] with n hn hx
    have hp := nonneg h n
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
    have ha := hn.total (h n).1 (h n).2
    change |worst d n (δ n) - target d n * amount δ n| ≤ e * (1+2*amount δ n) at ha
    change worst d n (δ n) < ε/16 at hx
    linarith only [hx,h₂,(abs_le.mp ha).1,mul_le_mul_of_nonneg_right h₁ hp,
      mul_le_mul_of_nonneg_right (target_range d n).1 hp]
  · intro ht
    simpa only [mul_zero,sub_zero] using approximation hd h ht

theorem lower (hd : 3 ≤ d) (h : ∀ n, 0 ≤ δ n ∧ δ n ≤ 1) :
    Tendsto (fun n => shortfall d n (δ n)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (1-δ n)^n) atTop (𝓝 0) := by
  constructor
  · intro hm
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have he' : 0 < ε/8 := by positivity
    filter_upwards [Effect.uniform hd he',hm.eventually (gt_mem_nhds he')] with n hn hx
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (endpoint (h n).1 (h n).2 n).1]
    change shortfall d n (δ n) < ε/8 at hx
    linarith [(hn.deficit (h n).1 (h n).2).1]
  · intro hm
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have he' : 0 < ε/2 := by positivity
    filter_upwards [Effect.uniform hd he',hm.eventually (gt_mem_nhds he')] with n hn hx
    rw [Real.dist_eq,sub_zero,abs_of_nonneg
      (shortfall_nonneg hn.positive hn.order (h n).2)]
    change (1-δ n)^n < ε/2 at hx
    linarith [(hn.deficit (h n).1 (h n).2).2]

end Limits

end

end PositivePermanents
