module

public import PlexMaximum.Rare.Weighted.Averages

@[expose] public section

/-! Two applications of the tangent bound for the logarithm. -/

namespace PlexMaximum.Rare.Weighted

open Finset
open scoped Classical

noncomputable section

variable {m : ℕ} {w : Weight m} {S : Finset (Matching m)}

variable {ι : Type} [Fintype ι] {F H : ι → ℝ}

theorem log_ratio_sum (hf : ∀ i, 0 < F i) (hh : ∀ i, 0 < H i) :
    (∑ i, Real.log (F i)) - (∑ i, Real.log (H i)) ≤
      (∑ i, F i / H i) - ∑ _i : ι, (1:ℝ) := by
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← Real.log_div (hf i).ne' (hh i).ne']
  exact Real.log_le_sub_one_of_pos (div_pos (hf i) (hh i))

theorem log_compare (hf : ∀ i, 0 < F i) (hh : ∀ i, 0 < H i)
    (h : (∑ i, F i / H i) ≤ ∑ _i : ι, (1:ℝ)) :
    (∑ i, Real.log (F i)) ≤ ∑ i, Real.log (H i) :=
  sub_nonpos.mp ((log_ratio_sum hf hh).trans (sub_nonpos.mpr h))

theorem ratio_compare (hf : ∀ i, 0 < F i) (hh : ∀ i, 0 < H i)
    (h : (∑ i, Real.log (H i)) ≤ ∑ i, Real.log (F i)) :
    (∑ _i : ι, (1:ℝ)) ≤ ∑ i, F i / H i :=
  sub_nonneg.mp ((sub_nonneg.mpr h).trans (log_ratio_sum hf hh))

variable {p : Matching m}

/-- The product comparison is made only after summing the logarithms over priorities. -/
theorem inverse_product (hm : 0 < m) (h : Regular w S) (hp : p ∈ S)
    (hr : ∀ i, (∑ q : Priorities m, pool w q p i / allowance (q i)) ≤
      ∑ _q : Priorities m, (1:ℝ)) :
    (∑ _q : Priorities m, (1:ℝ)) ≤ ∑ q : Priorities m, budget m / ∏ i, pool w q p i := by
  apply ratio_compare (F := fun _ => budget m) (H := fun q => ∏ i, pool w q p i)
    (fun _ => budget_pos m) (fun q => prod_pos fun i _ => pool_pos h hp q i)
  have he (q : Priorities m) : Real.log (∏ i, pool w q p i) = ∑ i, Real.log (pool w q p i) :=
    Real.log_prod (fun i _ => (pool_pos h hp q i).ne')
  simp only [he]
  rw [← log_total hm, sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun i _ => log_compare (F := fun q => pool w q p i)
    (H := fun q => allowance (q i)) (fun q => pool_pos h hp q i)
    (fun q => allowance_pos (q i)) (hr i)

theorem weighted_product (hm : 0 < m) (h : Regular w S) (hp : p ∈ S)
    (hr : ∀ i, (∑ q : Priorities m, pool w q p i / allowance (q i)) ≤
      ∑ _q : Priorities m, (1:ℝ)) :
    (∑ _q : Priorities m, productAt w p) ≤
      ∑ q : Priorities m, budget m * ∏ i, share w q p i := by
  calc
    _ = productAt w p * ∑ _q : Priorities m, (1:ℝ) := by rw [mul_sum]; simp
    _ ≤ productAt w p * ∑ q : Priorities m, budget m / ∏ i, pool w q p i :=
      mul_le_mul_of_nonneg_left (inverse_product hm h hp hr) (weight_pos h hp).le
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun q _ => ?_
      simp only [share,prod_div_distrib,productAt]
      ring

end

end PlexMaximum.Rare.Weighted
