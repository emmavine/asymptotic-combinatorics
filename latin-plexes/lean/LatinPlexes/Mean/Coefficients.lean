module

public import LatinPlexes.Mean.Expectation
public import LatinPlexes.Series.Conclusion
public import LatinPlexes.Skeleton

@[expose] public section

/-! The polynomial of diagonals whose projections have multiplicity at most two. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Pivot Tensor Fibres

namespace Mean

variable {n r k : ℕ} {L : Square n} {D : Finset (Entry (r*n))}

def good (L : Square n) (r k : ℕ) := (lifted L r k).filter Fibres.Small

def level (L : Square n) (r k j : ℕ) := (good L r k).filter fun D => doubles D = j

def coeff (L : Square n) (r k : ℕ) (b : ℝ) (j : ℕ) :=
  ((level L r k j).card : ℝ) / (b * volume n r k)

theorem level_zero (L : Square n) (r k : ℕ) : level L r k 0 = simple L r k := by
  ext D
  simp only [level,good,mem_filter,mem_simple,clean_iff,and_assoc]

theorem boxed (hn : 1 ≤ n) (hr : 1 ≤ r) (hk : k ≤ r*n) (hL : IsLatin L)
    {b δ : ℝ} (hb : 1 ≤ b) (htest : Test L r k b δ) (hd : δ ≤ 1) :
    Series.Box (coeff L r k b) := by
  have hw := mul_pos (show 0 < b by linarith) (Assembly.volume_pos hn hr hk)
  intro j
  have hsub : level L r k j ⊆ lifted L r k :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have hc : ((level L r k j).card : ℝ) ≤ (lifted L r k).card := by
    exact_mod_cast card_le_card hsub
  exact ⟨div_nonneg (by positivity) hw.le,
    (div_le_div_of_nonneg_right hc hw.le).trans (mass hn hr hL htest hd)⟩

theorem series_eq (L : Square n) (r k : ℕ) (b t : ℝ) :
    Series.value (coeff L r k b) t = (∑ D ∈ good L r k, product t D) / (b * volume n r k) := by
  let J := (good L r k).image doubles
  unfold Series.value
  rw [tsum_eq_sum (s:=J)]
  · rw [← sum_fiberwise_of_maps_to (t:=J) (g:=doubles)
      (fun D hD => mem_image_of_mem doubles hD) (product t),sum_div]
    refine sum_congr rfl fun j _ => ?_
    have he : ∑ D ∈ level L r k j, product t D =
        ∑ _D ∈ level L r k j, (1-t^2)^j := by
      refine sum_congr rfl fun D hD => ?_
      obtain ⟨hg,hj⟩ := mem_filter.mp hD
      rw [product_small (mem_filter.mp hg).2,hj]
    unfold coeff
    rw [sum_const,nsmul_eq_mul] at he
    rw [div_mul_eq_mul_div,← he]
    rfl
  · intro j hj
    have hz : level L r k j = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun D hD he => hj (mem_image.mpr ⟨D,hD,he⟩)
    simp [coeff,hz]

end Mean

end

end LatinPlexes
