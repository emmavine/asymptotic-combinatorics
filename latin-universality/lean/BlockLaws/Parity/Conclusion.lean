module

public import BlockLaws.Parity.Profile

@[expose] public section

namespace BlockLaws.Parity

open Finset Matrix Comparison.Lattice

variable {n D i j k : ℕ}

noncomputable section


theorem in_original {A : Array3 n D} {l : Mark D} {U : Frame D} {L δ : ℝ}
    (h : Presented A l U L δ) : Lines A l := by
  obtain ⟨T,e,rfl,rfl,_,hf,_⟩ := h
  exact U.lines hf

/-- The gap persists for nonnegative arrays with identical line sums and Gram. -/
theorem obstruction : Obstruction := by
  obtain ⟨C,hC,N,hN,hU⟩ := lattice_overlap 1 zero_lt_one 6 1 2
    (by norm_num) zero_lt_one (by decide)
  refine ⟨C,hC,max N 4,hN.trans (le_max_left ..),?_⟩
  intro n hn
  have hn' : 4 ≤ n := (le_max_right ..).trans hn
  have hn₀ : 0 < n := by omega
  let _ : NeZero n := ⟨hn₀.ne'⟩
  obtain ⟨a,b,c,d,h⟩ := four hn'
  obtain ⟨hA,hGA⟩ := first_array h
  obtain ⟨hB,hGB⟩ := second_array h
  have hla := in_original hA
  have hlb := in_original hB
  refine ⟨_,_,?_,hla,hlb,hGA,hGB,?_⟩
  · intro x y z e
    exact ⟨pattern_nonneg 3 1 (by decide) (by decide) _,
      mul_nonneg (by norm_num) (pattern_nonneg 1 0 (by decide) (by decide) _)⟩
  intro i j k s t u hs ht hu
  obtain ⟨hb,he⟩ := overlap_tv hn₀ hs ht hu hla hlb
  refine ⟨_,hb,he,?_⟩
  rw [sub_sub_cancel]
  have hl := hU n ((le_max_left ..).trans hn) s t u hs ht hu _ _ _ _ _
    hA hB (hGA.trans hGB.symm) twoClasses oneClass
  norm_num only [factor, Nat.cast_ofNat,Nat.cast_one, max_eq_left (show (1:ℝ) ≤ 2 by norm_num)] at hl
  exact hl

end
end BlockLaws.Parity
