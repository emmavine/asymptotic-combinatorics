module

public import PermutationDecompositions.Local.Rectangle
public import PermutationDecompositions.Skeleton

@[expose] public section

/-! The local norm bound. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Local

/-- The two small vertex sets may intersect. -/
theorem norm : LocalInput := by
  intro V A ι _ _ _ _ _ _ _ G M H hH ht k b hk hb S T hs ht'
  have hu : ((S ∪ T).card : ℝ) ≤ 2*k := by
    have hc : ((S ∪ T).card : ℝ) ≤ S.card + (T.card : ℝ) := by
      exact_mod_cast card_union_le S T
    linarith
  obtain ⟨R,hr⟩ := orient M hH ht hk (S ∪ T) hu
  have hd : 0 < (Fintype.card A : ℝ) := by positivity
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have he : 4 * (H * Real.log (2*k) / Real.log 2) ≤ b^2 * (Fintype.card A : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ h2, ← mul_assoc]
    exact hb
  intro f g
  rw [normalize, div_pow,div_le_iff₀ (by positivity)]
  have hre := rectangle M hr subset_union_left subset_union_right f g
  apply hre.trans
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hd.le)
      (by positivity : 0 ≤ ∑ x ∈ S, f x ^ 2)) (by positivity : 0 ≤ ∑ y ∈ T, g y ^ 2)).trans ?_
  exact le_of_eq (by ring)

end Local

end

end PermutationDecompositions
