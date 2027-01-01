module

public import SpectralFactors.Far.Skeleton
public import SpectralFactors.Far.Base
public import SpectralFactors.Far.Supply

@[expose] public section

/-! One integer split realizes both sets of requirements. -/

namespace SpectralFactors.Far

open Finset Real
open scoped Classical

noncomputable section

theorem arithmetic : Arithmetic := by
  intro d x v b
  have hx := b.pos
  have htarget := b.target
  obtain ⟨s,h₁,h₂,h₃⟩ := b.round htarget
  have hs : (d:ℝ) ≤ 2*s*x^2 := by
    rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)] at h₁
    linarith only [h₁]
  have hcap : 2*(s:ℝ) ≤ d := by linarith only [h₂,b.target_cap]
  have hcap' : 2*s ≤ d := by exact_mod_cast hcap
  have hD : d-s+s = d := by omega
  have hq := b.lower_s hs
  have hlarge : x ≤ s := (le_self_pow₀ b.one (by decide : 16000 ≠ 0)).trans hq
  have hsize := (b.step (by norm_num : (2:ℝ) ≤ 100000) (by decide : 2 < 16000)).trans hq
  refine ⟨d-s,s,hD,by omega,(le_div_iff₀ (by positivity)).mp h₂,?_,hlarge,
    b.base_plan rfl h₂ h₃,b.supply_plan hD hs hcap⟩
  linarith only [hs,mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg s)]
end

end SpectralFactors.Far
