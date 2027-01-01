module

public import Splitting.Interfaces

@[expose] public section

/-! # The theorem from its four main steps -/

namespace Splitting
open Finset ProperPlex Selection Probabilities

theorem split_laws (hL : LatinCore) (hS : SteinerCore) (hD : Duality) (hA : Assembly) :
    SplitLaws := by
  intro α ha
  obtain ⟨β, hb, hle, hA⟩ := hA α ha
  obtain ⟨R₁, hL⟩ := hL
  obtain ⟨R₂, hS⟩ := hS
  obtain ⟨R₃, hD⟩ := hD
  refine ⟨β, hb, hle, fun m hm η hη => ?_⟩
  obtain ⟨R₄, hA⟩ := hA m hm η hη
  refine ⟨max (max R₁ R₂) (max R₃ R₄), fun n r hs hr => ?_⟩
  simp only [max_le_iff] at hr
  obtain ⟨⟨r₁, r₂⟩, r₃, r₄⟩ := hr
  obtain ⟨hn, hc, he⟩ := phase_parameters hs
  have hp := Nat.pow_pos (n := 50) hs.r_pos
  have h48 : 48 ≤ r := by have := hs.large; omega
  constructor
  · intro L hl k hk
    have hg := latin_geometry hl
    have h0 : latinOK n 0 := Or.inr ⟨0, rfl⟩
    obtain ⟨t, ht⟩ := Stage.select hg.three hg.linear h48 hs.n_pos hg.reg hg.law hg.q_le
      hg.degree_hi (hl.smallPacking hn) hs.upper he ((n : ℝ) ^ 20)
    obtain ⟨W, hW⟩ := hD hs r₃ hc hg h0 ht (hL n r hs r₁ L hl)
    exact hA hs r₄ hc hg h0 (latin_arithmetic hl hp hs.arithmetic_latin) ht hW hk
  · intro B hB k hk
    have h9 : 9 ≤ n := (by decide : 9 ≤ phaseOrder).trans hn
    have hg := steiner_geometry hB h9
    have h0 : steinerOK n 0 := by simp [steinerOK]
    obtain ⟨t, ht⟩ := Stage.select hg.three hg.linear h48 hs.n_pos hg.reg hg.law hg.q_le
      hg.degree_hi (hB.smallPacking hn) hs.upper he ((n : ℝ) ^ 20)
    obtain ⟨W, hW⟩ := hD hs r₃ hc hg h0 ht (hS n r hs r₂ B hB)
    exact hA hs r₄ hc hg h0 (full_steiner_arithmetic hB hp hs.arithmetic_steiner) ht hW hk

/-- The main theorem from its four main steps, all proved in other files. -/
theorem ordered_splittings (hL : LatinCore) (hS : SteinerCore) (hD : Duality) (hA : Assembly) :
    OrderedSplittings :=
  ordered_splittings_of_laws (split_laws hL hS hD hA)

theorem four_quarters (hL : LatinCore) (hS : SteinerCore) (hD : Duality) (hA : Assembly) :
    FourQuarters :=
  (ordered_splittings hL hS hD hA).four_quarters

end Splitting
