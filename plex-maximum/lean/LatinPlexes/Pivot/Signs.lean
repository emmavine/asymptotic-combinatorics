module

public import LatinPlexes.Pivot.Blocks

@[expose] public section

/-! Comparison of the two signs detects a block used at least three times. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)

namespace Pivot

variable {α : Type*}

theorem term_mono {t : ℝ} (ht : 0 ≤ t) (U : Finset α) :
    term t U ≤ term (-t) U := by
  by_cases hu : U = ∅
  · simp [hu]
  have hc : (1:ℝ) ≤ U.card := by
    exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr hu))
  have h : (-t)^U.card ≤ t^U.card :=
    (le_abs_self _).trans (by rw [abs_pow,abs_neg,abs_of_nonneg ht])
  unfold term
  apply mul_le_mul_of_nonpos_left h
  rw [show 3 = 2+1 from rfl, pow_succ]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hc)

theorem mono {t : ℝ} (ht : 0 ≤ t) (S : Finset α) :
    block t S ≤ block (-t) S := sum_le_sum (fun U _ => term_mono ht U)

theorem gap {t : ℝ} (ht : 0 ≤ t) {S : Finset α} (hs : 3 ≤ S.card) :
    16*t^3 ≤ block (-t) S - block t S := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hs
  unfold block
  rw [← sum_sub_distrib]
  calc
    _ = term (-t) U - term t U := by
      unfold term
      rw [hc]
      push_cast
      ring
    _ ≤ _ := single_le_sum (f:=fun U => term (-t) U - term t U)
      (fun V _ => sub_nonneg.mpr (term_mono ht V)) (mem_powerset.mpr hu)

theorem large {t : ℝ} (ht : 0 ≤ t) {S : Finset α} (hs : 3 ≤ S.card) :
    (1+16*t^3) * block t S ≤ block (-t) S := by
  have h := mul_le_mul_of_nonneg_left (block_le ht S) (by positivity : 0 ≤ 16*t^3)
  linarith [gap ht hs]

end Pivot

end

end LatinPlexes
