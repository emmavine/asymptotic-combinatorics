module

public import RuskeySavage.Statements.Tools
public import RuskeySavage.Tools.SpectralGap

@[expose] public section

/-!
# The lists, the Poincaré inequality in a region, and the relay lemma
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Proofs

/-- **The lemma on the lists.** -/
theorem toolLists : ToolLists := by
  intro n _ M o hM hc
  have hM' := hM.1.2
  exact ⟨fun x => sum_tcount_le hM' o x, fun x i hi i' hi' h h' => not_goodPair_unique hM' hi hi' h h',
    fun x => card_list1 hM' o x,
    fun hn => ⟨fun x => list1_large hM' o hn x, fun i x hg => list2_large hM' hn hg,
      fun x i i' _ hi hi' => list3_large hM' hn hi hi'⟩,
    fun j i hi => list4_large hM' hc j hi⟩

/-- **The Poincaré inequality in a region (i).** -/
theorem toolPoincare : ToolPoincare := by
  intro n _ M o hM hc j g
  have h := region_poincare hM.1.2 hc j g
  unfold regMean at h
  rw [card_region]
  exact h

/-- **The Poincaré inequality in a region (ii).** -/
theorem toolTwoValues : ToolTwoValues := by
  intro n _ M o hM hc g j₀ hj
  refine two_values hM.1.2 hc g j₀ ?_
  convert hj
  exact Iff.rfl

/-- **The relay lemma.** -/
theorem toolRelay : ToolRelay := by
  intro C l₀ ρ₀ hC _ hρ n hn7 hn M o j hM α _ _ pos H Ω A hpos hfib _ hΩ hlow hA hgood hdir g
  have h : RelayHyp C l₀ ρ₀ M o j pos H A :=
    { pos_mem := hpos
      fiber := hfib
      nonempty := fun x hx => (hA x hx).1
      star := fun p q hq => (hA (pos p) (hpos p)).2.2.1 p rfl q hq
      path := fun x hx => (hA x hx).2.2.2
      good := hgood
      dir := fun i hi => by convert hdir i hi }
  exact relay h hM.2 hC hρ hn7 hn hΩ.nonneg hlow g

end Combined
