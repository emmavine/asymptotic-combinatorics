module

public import Discrepancy.Main
public import Spectre.Theorem

/-!
# The theorems

The discrepancy is deduced from the trilinear bound; the two corollaries follow from it.
-/

@[expose] public section

namespace Discrepancy

open Finset Equiv Filter Topology Intercalates Intercalates.Assembly
open scoped Classical

/-- The discrepancy of boxes. -/
theorem theorem_discrepancy : TheoremDiscrepancy := Spectre.theoremDiscrepancy'

theorem theorem_emptyBoxes : TheoremEmptyBoxes := by
  obtain ⟨A, A0', h⟩ := theorem_discrepancy
  refine ⟨A, A0', ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun n => ?_) (fun n => prob_le_one _)
  exact prob_mono fun F _ low => smallEmpty_of_low A0'.le low

theorem theorem_existence : TheoremExistence := by
  obtain ⟨A, A0', h⟩ := theorem_discrepancy
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 (h.eventually_const_lt (show (0 : ℝ) < 1 by norm_num))
  refine ⟨A, A0', n₀, fun n h' => ?_⟩
  have p := hn n h'
  unfold prob at p
  have c : 0 < ((latinSquares n).filter (LowDiscrepancy A)).card := by
    by_contra z
    rw [Nat.eq_zero_of_not_pos z, Nat.cast_zero, zero_div] at p
    exact lt_irrefl _ p
  obtain ⟨F, hF⟩ := card_pos.1 c
  obtain ⟨a, b⟩ := mem_filter.1 hF
  exact ⟨F, mem_latinSquares.1 a, b⟩


end Discrepancy
