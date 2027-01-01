module

public import ArrayPermanents.Extrema.Integral

@[expose] public section

/-! The asymptotic ratio, with strict separation of the two extrema. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

open PerfectCovers (maximumCount latinTop)
open Filter Topology

theorem integral_asymptotic (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, n % 4 = 2 →
      ∃ v : Weights 3 n, IntegralBest v ∧
        |value v - Real.exp (-(1:ℝ)/2)/2| ≤ ε := by
  obtain ⟨Nl,hn,hl⟩ := PerfectCovers.maximum_all_orders 1 one_pos
  obtain ⟨Nu,hu⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp PerfectCovers.maximum_limit ε he)
  refine ⟨max Nl Nu,le_max_of_le_left hn,?_⟩
  intro n hn' hn4
  obtain ⟨L,hL,_⟩ := (hl n (le_of_max_le_left hn')).2
  obtain ⟨v,hv,hv'⟩ := integral_best (hn.trans (le_of_max_le_left hn')) ⟨L,hL⟩
  refine ⟨v,hv,?_⟩
  have ha := hu n (le_of_max_le_right hn')
  simp only [Real.dist_eq,if_pos hn4,sub_zero] at ha
  have hp := Real.exp_pos (-(1:ℝ)/2)
  have he' : Real.exp (-(1:ℝ)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  rw [hv',show (maximumCount n:ℝ) / latinTop n * Real.exp (-(1:ℝ)/2) -
      Real.exp (-(1:ℝ)/2)/2 =
    ((maximumCount n:ℝ) / latinTop n - 1/2) * Real.exp (-(1:ℝ)/2) by ring,abs_mul,abs_of_pos hp]
  exact (mul_le_of_le_one_right (abs_nonneg _) he').trans ha.le

theorem ratio_near {a b ε : ℝ} (hb : 0 < b) (ha : b < a) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x-a| ≤ δ → |y-b| ≤ δ →
      0 < y ∧ y < x ∧ |x/y-a/b| ≤ ε := by
  have h : ContinuousAt (fun z : ℝ × ℝ => z.1 / z.2) (a,b) :=
    continuousAt_fst.div continuousAt_snd hb.ne'
  obtain ⟨t,ht,hh⟩ := Metric.continuousAt_iff.mp h ε he
  let δ := min (min (t/2) (b/2)) ((a-b)/3)
  have ht' : δ < t := lt_of_le_of_lt (min_le_of_left_le (min_le_left _ _)) (by linarith)
  have hb' : δ ≤ b/2 := min_le_of_left_le (min_le_right _ _)
  have ha' : δ ≤ (a-b)/3 := min_le_right _ _
  have hp : 0 < a-b := by linarith
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro x y hx hy
  have hxy : dist (x,y) (a,b) < t := by
    simpa [Prod.dist_eq,Real.dist_eq] using max_lt (hx.trans_lt ht') (hy.trans_lt ht')
  obtain ⟨hxl,hxu⟩ := abs_le.mp hx
  obtain ⟨hyl,hyu⟩ := abs_le.mp hy
  refine ⟨by linarith, by linarith, ?_⟩
  simpa only [Real.dist_eq] using (hh hxy).le

theorem integrality_gap (hm : MaximumLimit 3) : IntegralityGap := by
  intro ε he
  have hp : 0 < Real.exp (-(1:ℝ)/2)/2 := by positivity
  have hlt : Real.exp (-(1:ℝ)/2)/2 < Real.exp (-(1:ℝ)/4)/2 := by
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by norm_num)) (by norm_num)
  obtain ⟨δ,hd,hδ⟩ := ratio_near hp hlt he
  obtain ⟨Nl,hl,hv⟩ := integral_asymptotic δ hd
  obtain ⟨Nu,hu,hw⟩ := hm δ hd
  refine ⟨max Nl Nu,le_max_of_le_left hl,?_⟩
  intro n hn he'
  obtain ⟨w,hw,huw⟩ := hw n (le_of_max_le_right hn)
  obtain ⟨v,⟨hv,hi,hb⟩,hlv⟩ := hv n (le_of_max_le_left hn) he'
  have hex : exceptional 3 n := ⟨by decide,he'⟩
  rw [target,if_pos hex,if_pos rfl] at huw
  have hr : Real.exp (-(1:ℝ)/4)/2 / (Real.exp (-(1:ℝ)/2)/2) = Real.exp (1/4) := by
    rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0),← Real.exp_sub]
    congr 1
    norm_num
  rw [← hr]
  exact ⟨w,v,hw,hv,hi,hb,hδ _ _ huw hlv⟩

end

end ArrayPermanents.Extrema
