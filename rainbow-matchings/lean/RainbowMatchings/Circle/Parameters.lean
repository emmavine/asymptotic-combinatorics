module

public import RainbowMatchings.Reduction

@[expose] public section

/-! Selecting a radius and a fixed loss in the quartic estimate. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Circle

open Filter Topology

theorem radius (d : ℕ) : ∃ r : ℝ, 1 < r ∧ r^d ≤ 9/8 := by
  have hc : ContinuousAt (fun x : ℝ => x^d) 1 := by fun_prop
  have he : ∀ᶠ x in 𝓝[>] (1:ℝ), x^d < 9/8 :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by simp; norm_num))
  exact (he.and self_mem_nhdsWithin).exists.imp fun _ h => ⟨h.2,h.1.le⟩

theorem choose {r : ℝ} (hr : 1 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ N : ℕ, ∀ n ≥ N,
      1+12 / Real.sqrt n ≤ r*(1-δ)^4 := by
  have hc : ContinuousAt (fun x : ℝ => r*(1-x)^4) 0 := by fun_prop
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), 1 < r*(1-x)^4 :=
    hc.continuousWithinAt.eventually (lt_mem_nhds (by simpa using hr))
  obtain ⟨δ,hδ,hd,h₀⟩ := (he.and (show ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 ∧ 0 < x from
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (show ∀ᶠ x in 𝓝 (0:ℝ), x < 1
      from gt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin)).exists
  refine ⟨δ,h₀,hd.le,?_⟩
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=(12:ℝ))).div_atTop hs)
  rw [add_zero] at ht
  exact eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ) |>.mono fun n hn => hn.le)

end Circle

end

end RainbowMatchings
