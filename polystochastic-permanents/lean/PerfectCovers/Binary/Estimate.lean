module

public import PerfectCovers.Binary.Pack
public import PerfectCovers.Binary.Approximation
public import PerfectCovers.Binary.Lower
public import PerfectCovers.Binary.Obstruction
public import PerfectCovers.Full.Formula
public import PerfectCovers.Directions.Conclusion

@[expose] public section

/-! The deterministic lower bound at orders congruent to two modulo four. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped Classical

noncomputable section

theorem binary_approximation : Binary.Approximation :=
  Binary.approximation_of_sum Binary.latin_law (Binary.sum_bound Binary.character_pack)
    full_formula fine_separation

theorem half_lower :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, n % 4 = 2 →
      ∃ L : Square n, IsLatin L ∧ (1/2-δ)*latinTop n ≤ (count L n:ℝ) :=
  Binary.lower_of_approximation Binary.latin_law binary_approximation

end

end PerfectCovers
