module

public import Mathlib

@[expose] public section

/-! Recovering the coefficient of degree zero by real analytic continuation. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Series

open Topology Filter FormalMultilinearSeries
open scoped ENNReal NNReal

def Box (f : ℕ → ℝ) : Prop := ∀ j, f j ∈ Set.Icc (0:ℝ) 2

def value (f : ℕ → ℝ) (t : ℝ) : ℝ := ∑' j, f j * (1-t^2)^j

theorem scalar (f : ℕ → ℝ) (t : ℝ) :
    value f t = ofScalarsSum f (1-t^2) := by
  simp only [ofScalars_sum_eq,smul_eq_mul,value]

theorem analytic {f : ℕ → ℝ} (hf : Box f) :
    AnalyticOnNhd ℝ (value f) (Set.Ioo 0 (4/3)) := by
  let p := ofScalars ℝ f
  have hr : 1 ≤ p.radius := by
    have hr' := p.le_radius_of_bound 2 (r:=1) (by
      intro j
      simp only [p,ofScalars_norm, Real.norm_eq_abs,NNReal.coe_one,one_pow,mul_one,
        abs_of_nonneg (hf j).1]
      exact (hf j).2)
    simpa using hr'
  have ha := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hr)).analyticOnNhd
  have he : value f = p.sum ∘ (fun t : ℝ => 1-t^2) := funext (scalar f)
  rw [he]
  intro t ht
  have h : |1-t^2| < 1 := by
    rcases ht with ⟨hl,hu⟩
    exact abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
  have hm : 1-t^2 ∈ Metric.eball (0:ℝ) p.radius := by
    rw [Metric.mem_eball,edist_dist,Real.dist_eq,sub_zero]
    exact (ENNReal.ofReal_lt_one.mpr h).trans_le hr
  have hu : AnalyticAt ℝ (fun x : ℝ => 1-x^2) t :=
    analyticAt_const.sub (analyticAt_id.pow 2)
  exact (ha _ hm).comp (f:=fun x : ℝ => 1-x^2) hu

theorem identify {f : ℕ → ℝ} (hf : Box f) {ρ β α : ℝ} (hp : 0 < ρ) (hr : ρ ≤ 1)
    (he : ∀ t : ℝ, 0 < t → t < ρ → value f t = Real.exp (β-α*t^2)) :
    f 0 = Real.exp (β-α) := by
  have hg : AnalyticOnNhd ℝ (fun x : ℝ => Real.exp (β-α*x^2)) (Set.Ioo 0 (4/3)) := by
    intro x _
    have h : AnalyticAt ℝ (fun t : ℝ => β-α*t^2) x :=
      analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow 2))
    exact h.rexp
  have hm : ρ/2 ∈ Set.Ioo 0 (4/3:ℝ) := ⟨by linarith, by linarith⟩
  have hnear : value f =ᶠ[𝓝 (ρ/2)] fun x : ℝ => Real.exp (β-α*x^2) := by
    filter_upwards [Ioo_mem_nhds (show 0 < ρ/2 by linarith) (show ρ/2 < ρ by linarith)]
      with t ht using he t ht.1 ht.2
  have h := (analytic hf).eqOn_of_preconnected_of_eventuallyEq hg
    (convex_Ioo (0:ℝ) (4/3)).isPreconnected hm hnear
  have heq := h (show (1:ℝ) ∈ Set.Ioo 0 (4/3:ℝ) from ⟨by norm_num, by norm_num⟩)
  simpa [scalar] using heq

end Series

end

end LatinPlexes
