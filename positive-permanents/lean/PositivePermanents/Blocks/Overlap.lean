module

public import PositivePermanents.Blocks.Replacement

@[expose] public section

/-! An error estimate for removing a union of stars, allowing multiple incidences. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]
  {d n : ℕ} {a : Labels d n G} {w : Weights d n} {F : Finset (Coord d n)}

/-- Inclusion and exclusion to first order. This extends the estimate for phase drift
in ArrayPermanents.Extrema.Local.overlap_bound to general pointwise errors. -/
theorem remove_stars (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (f : Cell d n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 2*toss w x) (F : Finset (Coord d n)) :
    ‖(∑ x, f x) - (∑ v ∈ F, ∑ x ∈ star v, f x) - ∑ x ∈ ordinary F, f x‖ ≤
      2*(F.card:ℝ)^2/n := by
  induction F using Finset.induction_on with
  | empty => simp [ordinary]
  | @insert p F hp ih =>
    let U := Extrema.star p
    let V := ordinary F
    have hh : (∑ x ∈ U, f x) + (∑ x ∈ V \ U, f x) =
        (∑ x ∈ V, f x) + ∑ x ∈ U \ V, f x := by
      have ha : U ∪ (V \ U) = V ∪ (U \ V) := by
        ext x
        simp only [mem_union,mem_sdiff]
        tauto
      rw [← sum_union (by exact disjoint_sdiff_self_right : Disjoint U (V \ U)),
        ← sum_union (by exact disjoint_sdiff_self_right : Disjoint V (U \ V)), ha]
    have hs : ‖∑ x ∈ U \ V, f x‖ ≤ 2*((F.card:ℝ)/n) := by
      have hc := conflicts hd hn hw p F
      rw [erase_eq_of_notMem hp] at hc
      refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => hf x)).trans ?_)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    rw [sum_insert hp,ordinary_add,card_insert_of_notMem hp,Nat.cast_succ]
    have he (a b : ℂ) :
        a - ((∑ x ∈ U, f x) + b) - (∑ x ∈ V \ U, f x) =
          (a-b-(∑ x ∈ V, f x)) - ∑ x ∈ U \ V, f x := by linear_combination -hh
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add ih hs).trans ?_)
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) F.card]

theorem remove_stars_bound (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (a : Labels d n G) (f : Cell d n → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 2*(toss w x * outside a x)) (F : Finset (Coord d n)) :
    ‖(∑ x, f x) - (∑ v ∈ F, ∑ x ∈ star v, f x)‖ ≤
      2*(F.card:ℝ)^2/n + 2*residualCost w a F := by
  have he (x : Cell d n) : ‖f x‖ ≤ 2*toss w x :=
    (hf x).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (toss_nonneg hw x) (by unfold outside; split <;> norm_num))
      (by norm_num))
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (remove_stars hd hn hw f he F) ?_)
  rw [residualCost,mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun x _ => hf x))

theorem class_slice (F : Finset (Coord d n)) (i : Fin d) (f : Coord d n → ℂ) :
    (∑ t, if (i,t) ∈ F then f (i,t) else 0) =
      ∑ v ∈ F, if v.1 = i then f v else 0 := by
  have he : (∑ v, if v.1 = i then (if v ∈ F then f v else 0) else 0) =
      ∑ v ∈ F, if v.1 = i then f v else 0 := by
    refine (sum_subset (subset_univ F) ?_).symm.trans ?_
    · intro v _ hv
      simp [hv]
    exact sum_congr rfl fun v hv => by simp [hv]
  rw [← he,Fintype.sum_prod_type,sum_comm]
  simp

end

end PositivePermanents.Blocks
