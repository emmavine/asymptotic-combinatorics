module

public import LatinPlexes.Pivot.Expand

@[expose] public section

/-! The contributions from multiplicities zero, one and two. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)

namespace Pivot

variable {α : Type*}

@[simp] theorem term_empty (t : ℝ) : term t (∅ : Finset α) = 1 := by
  simp [term]

@[simp] theorem at_zero (S : Finset α) : block 0 S = 1 := by
  unfold block
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · exact term_empty _
  · intro U _ hu
    simp [term,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hu))]

theorem term_le {t : ℝ} (ht : 0 ≤ t) (U : Finset α) (hu : U ≠ ∅) : term t U ≤ 0 := by
  have hc : (1:ℝ) ≤ U.card := by
    exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr hu))
  have hn := sub_nonpos.mpr hc
  unfold term
  rw [show 3 = 2+1 from rfl, pow_succ]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn) (pow_nonneg ht _)

theorem block_le {t : ℝ} (ht : 0 ≤ t) (S : Finset α) : block t S ≤ 1 := by
  classical
  calc
    _ ≤ ∑ U ∈ S.powerset, (if U = ∅ then (1:ℝ) else 0) := by
      refine sum_le_sum fun U _ => ?_
      split
      · subst U
        exact (term_empty _).le
      next h => exact term_le ht U h
    _ = _ := by simp

theorem small {S : Finset α} (hs : S.card ≤ 2) (t : ℝ) :
    block t S = if S.card = 2 then 1-t^2 else 1 := by
  classical
  have h (U : Finset α) (hu : U ∈ S.powerset) :
      term t U = (if U = ∅ then 1 else 0) -
        (if U = S then (if S.card = 2 then t^2 else 0) else 0) := by
    have hu' := mem_powerset.mp hu
    have hm := card_le_card hu'
    by_cases hz : U = ∅
    · subst U
      by_cases he : S = ∅
      · simp [he]
      · simp [Ne.symm he]
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    by_cases he : U = S
    · subst U
      rcases show S.card = 1 ∨ S.card = 2 by omega with hk | hk <;>
        norm_num [term,hk,hz]
    · have hlt : U.card < S.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hu',he⟩)
      have hk : U.card = 1 := by omega
      simp [term,hk,hz,he]
  unfold block
  rw [sum_congr rfl h,sum_sub_distrib]
  simp
  split <;> simp_all

end Pivot

end

end LatinPlexes
