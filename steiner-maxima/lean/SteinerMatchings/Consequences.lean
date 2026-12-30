module

public import SteinerMatchings.Statement

@[expose] public section

/-! The integral bounds from the two estimates. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

theorem large_matching_of_estimates (d : ℕ) (hd : 4 ≤ d)
    (hA : ThreeFree d) (hB : TwoFree d) : LargeMatching d := by
  obtain ⟨N,hdN,hN⟩ := hA 0 (1/2) (by norm_num)
  obtain ⟨δ,hδ,hB⟩ := hB
  obtain ⟨L,_,hL⟩ := hB 1 (by norm_num)
  refine ⟨max N L, le_trans hdN (le_max_left _ _), ?_⟩
  intro n hn E hE
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnL : L ≤ n := le_trans (le_max_right _ _) hn
  have hdn := hdN.trans hnN
  have hs (k : ℕ) (hk : d*k + 3 ≤ n) : (matchings E ∅ k).Nonempty := by
    have hu := hN n hnN E hE ∅ (by simp) k (by simpa)
    rw [card_empty] at hu
    have hp := mainTerm_pos (r := 0) (k := k) hdn (by omega)
    have hpos : (0 : ℝ) < count E ∅ k := by linarith [(abs_le.mp hu).1]
    exact card_pos.mp (by exact_mod_cast hpos)
  have he := Nat.mod_add_div n d
  split_ifs with h
  · by_cases hr : n % d = 2
    · have hp := mainTerm_pos (r := 0) (k := n/d) hdn (by omega)
      have hpos := (mul_pos hδ hp).trans_le (hL n hnL E hE (n/d) (by omega)).1
      exact card_pos.mp (by exact_mod_cast hpos)
    · apply hs
      omega
  · apply hs
    rw [Nat.mul_sub,Nat.mul_one]
    omega

end

end SteinerMatchings
