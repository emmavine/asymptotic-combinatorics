module

public import PositivePermanents.Applications.Edges

@[expose] public section

/-! Counting perfect matchings when all codegrees coincide. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents

namespace Applications

variable {d n t r : ℕ} {w : Weights d n} {E : Finset (Cell d n)} {C α γ : ℝ}

theorem count (hd : 0 < d) (h : Diffuse d) : DenseCounting d := by
  intro γ hg
  obtain ⟨c,hc,h⟩ := h (1/γ) 1 (by positivity) zero_lt_one
  obtain ⟨N,hN,h⟩ := h 1 zero_lt_one
  refine ⟨c,1/γ+1,hc,by positivity,N,hN,?_⟩
  intro n hn hs r E hr hE
  have hn' : 0 < n := by omega
  have hr' : 0 < r := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hr)
  have hw := (lines hr').mpr hE
  obtain ⟨hu,hl⟩ := h n hn _ hw (dense_light hd hn' hg hr hw).ge
  rw [div_one] at hu
  dsimp only
  rw [← edge_count hd hn' hr' E]
  exact ⟨mul_le_mul_of_nonneg_right (hl hs) (by positivity),
    mul_le_mul_of_nonneg_right hu (by positivity)⟩

end Applications

end

end PositivePermanents
