module

public import PositivePermanents.Limits.Upper

@[expose] public section

/-! The minimum when the expected number of replaced entries stays bounded. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Noise Effect Filter Real
open scoped Topology

namespace Limits

variable {d n : ℕ} {δ : ℕ → ℝ} {L ε : ℝ}

theorem scale_zero (h : Tendsto (fun n : ℕ => (n:ℝ)*δ n) atTop (𝓝 L)) :
    Tendsto δ atTop (𝓝 0) := by
  refine (h.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact mul_div_cancel_left₀ _ (show (n:ℝ) ≠ 0 by positivity)

theorem minimum (hd : 3 ≤ d) (h : ∀ n, 0 ≤ δ n ∧ δ n ≤ 1) (hz : Tendsto δ atTop (𝓝 0))
    (ht : Tendsto (fun n : ℕ => (1-δ n)^n) atTop (𝓝 L)) :
    Tendsto (fun n => minimumValue d n (δ n)) atTop (𝓝 (base d * (1-L))) := by
  have hh : Tendsto (fun n : ℕ => base d * (1-(1-δ n)^n)) atTop (𝓝 (base d * (1-L))) :=
    (tendsto_const_nhds.sub ht).const_mul _
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/8 := by positivity
  filter_upwards [Effect.uniform hd he',hz.eventually (gt_mem_nhds he'),
    Metric.tendsto_nhds.mp hh (ε/2) (by positivity)] with n hn hx ht'
  refine lt_of_le_of_lt (dist_triangle _ (base d * (1-(1-δ n)^n)) _) ?_
  rw [Real.dist_eq]
  have hu := hn.minimum (h n).1 (h n).2
  change δ n < ε/8 at hx
  linarith

end Limits

end

end PositivePermanents
