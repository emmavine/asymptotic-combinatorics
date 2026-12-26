module

public import Groups.Closing.Defs

/-!
# `Closing` from the three parts
-/

@[expose] public section

namespace Groups.ClosingProof

open Finset
open scoped Classical

theorem closing_of (f1 : TypicalExists) (f2 : FirstPart) (f3 : HallPart) : Closing := by
  intro a ha K
  obtain ⟨n1, h1⟩ := f1 a ha K
  obtain ⟨n2, h2⟩ := f2 a ha K
  obtain ⟨n3, h3⟩ := f3 a ha K
  refine ⟨max n1 (max n2 n3), fun M ι _ _ E U hn set => ?_⟩
  obtain ⟨S, T⟩ := h1 M ι E U (le_trans (le_max_left _ _) hn) set
  have v : S.draw.Valid E U := by
    refine ⟨fun c hc => T.cl_E c (mem_filter.1 hc).2, fun i => ?_, fun i => ?_, fun i => ?_, fun i v hv => ?_⟩
    · refine disjoint_left.2 fun v hv => T.lab_U i v fun h => ?_
      have := (mem_filter.1 hv).2
      rw [h] at this
      exact absurd this (by decide)
    · refine disjoint_left.2 fun v hv => T.lab_U i v fun h => ?_
      have := (mem_filter.1 hv).2
      rw [h] at this
      exact absurd this (by decide)
    · refine disjoint_left.2 fun v hv hw => ?_
      have a := (mem_filter.1 hv).2
      rw [(mem_filter.1 hw).2] at a
      exact absurd a (by decide)
    · intro h
      obtain ⟨k, x⟩ := v
      have q : k = 2 := h
      subst q
      exact (T.lab_sym i x).1 (mem_filter.1 hv).2
  refine ⟨S.draw, v, T.sizes, fun Eh Vh rest => ?_⟩
  obtain ⟨F0, first⟩ := h2 M ι E U (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn) set S T Eh Vh rest
  exact h3 M ι E U (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn) set S T Eh Vh rest F0 first

end Groups.ClosingProof
