module

public import DiscrepancyKN.Main
public import SpectreKN.Main

/-!
# The theorems

The discrepancy is deduced from the trilinear bound; the two corollaries follow from it.
-/

@[expose] public section

namespace DiscrepancyKN

open Finset Equiv Filter Topology Sequential
open scoped Classical

/-- The discrepancy of boxes. -/
theorem theorem_discrepancy : TheoremDiscrepancy := SpectreKN.discrepancy

theorem theorem_emptyBoxes : TheoremEmptyBoxes := by
  obtain ⟨A, A0, h⟩ := theorem_discrepancy
  refine ⟨A, A0, tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    unfold prob
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun F hF => ?_)) (Nat.cast_nonneg _)
    obtain ⟨a, b⟩ := mem_filter.1 hF
    exact mem_filter.2 ⟨a, smallEmpty_of_low (by omega) b⟩
  · refine Eventually.of_forall fun n => ?_
    unfold prob
    exact div_le_one_of_le₀ (Nat.cast_le.2 (card_filter_le _ _)) (Nat.cast_nonneg _)

theorem theorem_existence : TheoremExistence := by
  obtain ⟨A, A0, h⟩ := theorem_discrepancy
  obtain ⟨n₀, H⟩ := eventually_atTop.1 (h.eventually_const_lt (show (0 : ℝ) < 1 by norm_num))
  refine ⟨A, A0, n₀, fun n hn => ?_⟩
  have p := H n hn
  have ne : ((factorizations (2 * n)).filter (LowDiscrepancy A)).Nonempty := by
    rw [← card_pos]
    by_contra c
    unfold prob at p
    rw [show ((factorizations (2 * n)).filter (LowDiscrepancy A)).card = 0 by omega, Nat.cast_zero, zero_div] at p
    exact lt_irrefl _ p
  obtain ⟨F, hF⟩ := ne
  obtain ⟨a, b⟩ := mem_filter.1 hF
  unfold factorizations at a
  exact ⟨F, (mem_filter.1 a).2, b⟩


end DiscrepancyKN
