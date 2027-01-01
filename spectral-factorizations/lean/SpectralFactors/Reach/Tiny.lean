module

public import SpectralFactors.Bits.Identities
public import SpectralFactors.Scale.Variance

@[expose] public section

/-! Lower degrees on a nontrivial support and the expansion scales. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Budget Scale Bits

namespace Reach

variable {V I : Type} [Fintype V] [Fintype I] {A S T : Finset V} {R d k j : ℕ}
variable {x y : V} {P : FinProd} {G H : Edges V} {p : V → ℝ} {a : ℝ}

lemma empty_or_one (hs : S.card ≤ 1) (G : Edges V) (a : ℝ) : Expands G S a := by
  intro T ht
  have hh := card_sdiff_add_card_eq_card ht
  have he : min T.card (S \ T).card = 0 := by omega
  rw [he,Nat.cast_zero,mul_zero]
  exact Nat.cast_nonneg _

lemma singleton (hs : 2 ≤ S.card) (hx : x ∈ S) (hg : Expands G S a) :
    a ≤ deg G x := by
  have ht := singleton_subset_iff.mpr hx
  have hh := card_sdiff_add_card_eq_card ht
  have he := hg _ ht
  rw [card_singleton] at hh
  rw [cut_singleton,card_singleton,min_eq_left (by omega),Nat.cast_one,mul_one] at he
  exact he

def gap (R d j : ℕ) := tiny R j * d

def floorRate (R : ℕ) := Scale.unit R/8

lemma floor_pos (z : Large R d) : 0 < floorRate R := div_pos z.unit_pos (by norm_num)

lemma gap_pos (z : Large R d) (j : ℕ) : 0 < gap R d j := mul_pos (z.tiny_pos _) z.dpos

lemma start (z : Large R d) : gap R d 2 ≤ Scale.unit R*d/4 := by
  have he : 4*tiny R 2 ≤ Scale.unit R := by
    simpa [Scale.unit,tiny] using z.absorb (c:=4) (by norm_num) (by decide : 1 < 2)
  unfold gap
  linarith only [mul_le_mul_of_nonneg_right he z.dpos.le]

lemma gap_large (z : Large R d) (hj : j ≤ 6) : 2*(2*(tile R : ℝ)) ≤ gap R d j := by
  rw [gap,tiny,one_div,inv_mul_eq_div,tile_cast,le_div_iff₀ (pow_pos z.pos _)]
  rw [← mul_assoc, mul_assoc (2*2:ℝ),← pow_add]
  exact z.fit (by norm_num) (by omega)

lemma gap_small (z : Large R d) : 32*gap R d (j+4) ≤ d := by
  have hc : 32*tiny R (j+4) ≤ 1 := by
    simpa [tiny] using z.absorb (c:=32) (by norm_num) (i:=0) (j:=j+4) (by omega)
  rw [gap,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc z.dpos.le).trans_eq (one_mul _)

end Reach

end

end SpectralFactors
