module

public import BlockLaws.Expansion.Product
public import BlockLaws.Expansion.Polarization

/-!
# Uniform expansion of the normalized tilted transform

The numerical constant is independent of the order, dimension and law.
-/

@[expose] public section

namespace BlockLaws.Expansion
noncomputable section

/-- An explicit finite threshold for the relative expansion. -/
theorem expansion_512 : ExpansionAt 512 := by
  intro n k ι _ r F M H e hm hr hc hH he hs hcov w t hw ht hw' ht'
  have hu : 2 * e ≤ 1 := by
    have hl := le_mul_of_one_le_right he (one_le_pow₀ (n := 2) hH)
    linarith
  have hmom := moment_budget he (by linarith) hcov hw ht
  exact estimate_of_parts hs (residual_bound hm he hcov hw ht)
    (corrected_budget hr hc he hu hs hmom hw' ht')

/-- The uniform estimate needed for the central region of Fourier inversion. -/
theorem expansion : Transform.Expansion := ⟨512, by norm_num, expansion_512⟩

end
end BlockLaws.Expansion
