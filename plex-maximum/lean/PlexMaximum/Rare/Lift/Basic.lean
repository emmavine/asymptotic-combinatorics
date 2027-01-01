module

public import PlexMaximum.Rare.Statement

@[expose] public section

/-! A common family of matchings can be estimated with two choices of weights. -/

namespace PlexMaximum.Rare.Lift

open Finset
open scoped Classical

noncomputable section

variable {m : ℕ} {S : Finset (Matching m)} {w v : Weight m}

theorem product_pos (hw : Regular w S) {p : Matching m} (hp : p ∈ S) :
    0 < productAt w p :=
  prod_pos fun i _ => hw.positive p hp i

theorem two_weights (hb : WeightedBound) (hm : 0 < m)
    (hw : Regular w S) (hv : Regular v S) {B : ℝ}
    (h : ∀ p ∈ S, B ≤ productAt w p ∨ B ≤ productAt v p) :
    (S.card:ℝ) * B ≤ 2 * budget m := by
  calc
    _ = ∑ _p ∈ S, B := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, (productAt w p + productAt v p) := by
      refine sum_le_sum fun p hp => ?_
      rcases h p hp with h₁ | h₂
      · exact h₁.trans (le_add_of_nonneg_right (product_pos hv hp).le)
      · exact h₂.trans (le_add_of_nonneg_left (product_pos hw hp).le)
    _ ≤ _ := by
      rw [sum_add_distrib,two_mul]
      exact add_le_add (hb hm hw) (hb hm hv)

end

end PlexMaximum.Rare.Lift

