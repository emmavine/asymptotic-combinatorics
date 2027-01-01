module

public import ArrayPermanents.Extrema.Majorities

@[expose] public section

/-! Correction on the original exceptional set with explicit collision losses. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G} {p : Coord d n} {x : Cell d n}

theorem Shifts.ordinary_eq (hs : Shifts w a E μ α) (hx : x ∈ ordinary E) :
    defect (corrected a μ) x = defect a x := by
  refine sum_congr rfl fun i _ => ?_
  have hi : vertex x i ∉ E :=
    fun h => (mem_ordinary _ _).mp hx _ h (vertex_star x i)
  rw [corrected,show μ (i,x i) = 0 from hs.fixed _ hi,sub_zero]

theorem Shifts.singleton_eq (hs : Shifts w a E μ α)
    (hx : x ∈ star p) (ht : x ∈ ordinary (E.erase p)) :
    defect (corrected a μ) x = defect a x - μ p := by
  have he (i : Fin d) : μ (i,x i) = if i = p.1 then μ p else 0 := by
    by_cases hi : i = p.1
    · rw [if_pos hi,hi,(mem_star _ _).mp hx]
    have hn : vertex x i ≠ p := fun h => hi (congrArg Prod.fst h)
    have hu : vertex x i ∉ E :=
      fun h => (mem_ordinary _ _).mp ht _ (mem_erase.mpr ⟨hn,h⟩) (vertex_star x i)
    rw [if_neg hi]
    exact hs.fixed _ hu
  simp [defect,corrected,sum_sub_distrib,he]

theorem Shifts.fixed_miss (hs : Shifts w a E μ α) (hp : p ∉ E) :
    starMiss w a μ p = rate w a p := by
  rw [starMiss,hs.fixed _ hp]
  rfl

theorem Shifts.rate_le (hs : Shifts w a E μ α) (hd : 3 ≤ d) (hn : 0 < n)
    (hw : Polystochastic w) (p : Coord d n) :
    rate w (corrected a μ) p ≤ starMiss w a μ p + E.card/(n:ℝ) := by
  let T := ordinary (E.erase p)
  refine le_trans ?_ (add_le_add le_rfl (conflicts hd hn hw p E))
  rw [rate,starMiss,miss,show star p \ ordinary (E.erase p) =
    (star p).filter (fun x => x ∉ T) by ext; simp [T],sum_filter,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  by_cases ht : x ∈ T
  · rw [outside,hs.singleton_eq hx ht,sub_eq_zero,if_neg (not_not.mpr ht),add_zero]
  · have hh : outside (corrected a μ) x ≤ 1 := by unfold outside; split <;> norm_num
    rw [if_pos ht]
    exact (mul_le_of_le_one_right (toss_nonneg hw x) hh).trans (le_add_of_nonneg_left
      (mul_nonneg (toss_nonneg hw x) (by split <;> norm_num)))

theorem Shifts.cost_le (hs : Shifts w a E μ α) (hd : 3 ≤ d) (hn : 0 < n)
    (hw : Polystochastic w) :
    cost w (corrected a μ) ≤ excess w a μ (ordinary E) E + (E.card:ℝ)^2/n := by
  let f := fun x => toss w x * outside (corrected a μ) x
  have hf (x) : 0 ≤ f x := mul_nonneg (toss_nonneg hw x) (outside_nonneg _ _)
  rw [cost_sum (by omega) hn]
  have he : ∑ x ∈ ordinary E, f x = ∑ x ∈ ordinary E, toss w x * outside a x :=
    sum_congr rfl fun x hx => by simp only [f,outside,hs.ordinary_eq hx]
  have ht := union_bound f hf (univ \ ordinary E) E star
    (fun x hx => outside_star (mem_sdiff.mp hx).2)
  have hc : ∑ p ∈ E, ∑ x ∈ star p, f x ≤
      (∑ p ∈ E, starMiss w a μ p) + (E.card:ℝ)^2/n := by
    refine (sum_le_sum (s:=E) (fun p _ => hs.rate_le hd hn hw p)).trans_eq ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_div_assoc,sq]
  change ∑ x, f x ≤ _
  rw [← sum_sdiff (subset_univ (ordinary E)),he,excess]
  linarith [ht.trans hc]

end

end ArrayPermanents.Extrema
