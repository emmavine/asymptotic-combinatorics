module

public import SpectralFactors.Upper.Statement

@[expose] public section

/-! Reduction to a permutation count and a numerical estimate. -/

namespace SpectralFactors.Upper

open Finset Real
open scoped Classical

noncomputable section

def Estimate : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    cost d ≤ d * (log d - 2 + 32 * (d : ℝ) ^ (-(1 / 2 : ℝ)))

theorem combine (hc : Exact) (he : Estimate) : UpperStep (1 / 2) 32 1 := by
  intro d hd V _ _ G hs hr hp
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hcol : (0 : ℝ) < col G d := by exact_mod_cast hp
  have hlog := (Real.log_le_iff_le_exp hcol).mpr (hc V G d hs hr)
  unfold rate
  rw [div_le_iff₀ (by positivity)]
  refine hlog.trans ?_
  exact (mul_le_mul_of_nonneg_left (he d hd) (by positivity : 0 ≤ (Fintype.card V : ℝ) / 2)).trans_eq
    (by ring)

end

end SpectralFactors.Upper
