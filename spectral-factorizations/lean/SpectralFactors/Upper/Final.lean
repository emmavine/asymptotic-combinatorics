module

public import SpectralFactors.Upper.Peel
public import SpectralFactors.Upper.Estimate

@[expose] public section

/-! Universal upper bound for ordered one-factorizations. -/

namespace SpectralFactors.Upper

open Finset Real
open scoped Classical

noncomputable section

/-- A logarithmic correction, before relaxing it to a power of the degree. -/
theorem logarithmic {V : Type} [Fintype V] [Nonempty V] {G : Edges V} {d : ℕ}
    (hd : 1 ≤ d) (hs : Simple G) (hr : Regular G d) (hp : 0 < col G d) :
    rate G d ≤ log d - 2 + 2 * (1 + log d) ^ 2 / d := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hcol : (0 : ℝ) < col G d := by exact_mod_cast hp
  have hlog := (Real.log_le_iff_le_exp hcol).mpr (exactBound V G d hs hr)
  unfold rate
  rw [div_le_iff₀ (by positivity)]
  refine hlog.trans ((mul_le_mul_of_nonneg_left (cost_log hd) (by positivity)).trans_eq ?_)
  field_simp

/-- In fact the estimate holds at every positive degree. -/
theorem explicitBound : UpperStep (1 / 2) 32 1 :=
  combine exactBound estimate

/-- An absolute power saving, uniformly in the order. -/
theorem bound : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ d₀ : ℕ, UpperStep c K d₀ :=
  ⟨1 / 2, 32, by norm_num, by norm_num, 1, explicitBound⟩

end

end SpectralFactors.Upper
