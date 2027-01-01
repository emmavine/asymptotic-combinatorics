module

public import LatinPlexes.Series.Compact

@[expose] public section

/-! Uniform recovery from a family of estimates with parameter-dependent errors. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Series

open Topology Filter

theorem uniform {ρ : ℝ} (hp : 0 < ρ) (hr : ρ ≤ 1) (β α : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : ℕ → ℝ, Box f →
      (∀ t : ℝ, 0 < t → t < ρ →
        |value f t - Real.exp (β-α*t^2)| ≤ δ * (1+1/(8*t^3))) →
      |f 0 - Real.exp (β-α)| ≤ ε := by
  by_contra! h
  let d : ℕ → ℝ := fun m => 1/((m:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf happrox hbad using fun m : ℕ => h (d m) (by unfold d; positivity)
  obtain ⟨g,hg,φ,hφ,hfg⟩ := extract hf
  have heq : g 0 = Real.exp (β-α) := by
    refine identify hg hp hr (fun t ht ht' => ?_)
    have hv := converge (f:=f ∘ φ) (fun i => hf (φ i)) hfg ht (ht'.trans_le hr)
    have hlim := le_of_tendsto_of_tendsto
      (hv.sub_const (Real.exp (β-α*t^2))).abs
      ((hd.comp hφ.tendsto_atTop).mul_const (1+1/(8*t^3)))
      (Eventually.of_forall fun i => happrox (φ i) t ht ht')
    rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at hlim
    exact hlim
  have hlim := ge_of_tendsto ((tendsto_pi_nhds.mp hfg 0).sub_const (Real.exp (β-α))).abs
    (Eventually.of_forall fun i => (hbad (φ i)).le)
  rw [heq,sub_self,abs_zero] at hlim
  exact he.not_ge hlim

end Series

end

end LatinPlexes
