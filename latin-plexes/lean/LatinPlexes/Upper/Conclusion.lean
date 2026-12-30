module

public import LatinPlexes.Upper.Erase
public import LatinPlexes.Upper.Scale

@[expose] public section

/-! A sharp upper bound by deleting a marked cell. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Upper

def Near : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
    ∀ L : Square n, IsLatin L →
      |(count L r (r*n-1) : ℝ) - scale n r (r*n-1)| ≤ ε * scale n r (r*n-1)

theorem near_of_partial (h : PartialEstimate) : Near := by
  intro r hr ε he
  obtain ⟨N,hN,_,h⟩ := h r hr 1 le_rfl ε he
  exact ⟨N,hN,h⟩

theorem upper (h : Near) : UniversalUpper := by
  intro r hr ε he
  obtain ⟨N,hN,h⟩ := h r hr ε he
  refine ⟨N,hN,fun n hn L hL => ?_⟩
  have hn' := hN.trans hn
  have hb := (le_abs_self _).trans (h n hn L hL)
  have ht : (full L r : ℝ) * ((r*n:ℕ) : ℝ) ≤ count L r (r*n-1) := by
    exact_mod_cast deletion L r
  have hp : (0:ℝ) < ((r*n:ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hr hn'
  rw [scale_near hn' hr] at hb
  apply le_of_mul_le_mul_right _ hp
  exact ht.trans (by linarith)

theorem one_short (h : Near) : OneShort := by
  intro r hr
  obtain ⟨N,hN,h⟩ := h r hr (1/2) (by norm_num)
  refine ⟨N,hN,fun n hn L hL => ?_⟩
  have hb := (abs_le.mp (h n hn L hL)).1
  have hp := scale_pos (hN.trans hn) hr (Nat.sub_le (r*n) 1)
  have hg : (0:ℝ) < count L r (r*n-1) := by linarith
  obtain ⟨S,hS⟩ := card_pos.mp
    (show 0 < count L r (r*n-1) by exact_mod_cast hg)
  exact ⟨S,mem.mp hS⟩

theorem sharp (h : GroupEstimate) : AbelianSharp := by
  intro r hr he ε hε
  obtain ⟨N,hN,ht⟩ := h r hr he ε hε
  refine ⟨N,hN,fun n hn G _ e => ?_⟩
  have hcard : Nat.card (Abelianization G) = n := by
    exact (Nat.card_congr (Abelianization.equivOfComm (H:=G)).symm.toEquiv).trans
      ((Nat.card_congr e).trans (by simp))
  simpa only [hcard] using ht n hn G e

end Upper

end

end LatinPlexes
