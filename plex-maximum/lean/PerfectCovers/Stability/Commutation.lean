module

public import PerfectCovers.Stability.Normalized

@[expose] public section

/-! Column separation controls commutators of normalized rows. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

namespace Stability

variable {n : ℕ} {L : Square n} {κ : ℝ}

variable {I : Type} [Fintype I] (P : Phases I n)
  (R : Fin n → Equiv.Perm (Fin n)) (t : Fin n)

def path (x z : Fin n) (i : I) (y : Fin n) :=
  ‖P.g i (R x (R z y)) - scale P t x i * (scale P t z i * P.g i y)‖^2

theorem path_le (x z : Fin n) (i : I) (y : Fin n) :
    path P R t x z i y ≤ 2*(cost P R t x i (R z y) + cost P R t z i y) := by
  unfold path cost
  have he := sq_triangle (P.g i (R x (R z y))) (scale P t x i * P.g i (R z y))
    (scale P t x i * (scale P t z i * P.g i y))
  rwa [sq_unit_mul (scale_unit P t x i)] at he

theorem path_sum (x z : Fin n) :
    ∑ i, ∑ y, path P R t x z i y ≤ 2*(total P R t x + total P R t z) := by
  calc
    _ ≤ ∑ i, ∑ y, 2*(cost P R t x i (R z y) + cost P R t z i y) :=
      sum_le_sum fun i _ => sum_le_sum fun y _ => path_le P R t x z i y
    _ = _ := by
      have he (i : I) : ∑ y, cost P R t x i (R z y) = ∑ y, cost P R t x i y :=
        Equiv.sum_comp (R z) (cost P R t x i)
      simp only [← mul_sum, sum_add_distrib, he, total]

theorem path_diff (x z : Fin n) (i : I) (y : Fin n) :
    ‖P.g i (R x (R z y)) - P.g i (R z (R x y))‖^2 ≤
      2*(path P R t x z i y + path P R t z x i y) := by
  unfold path
  rw [mul_left_comm (scale P t z i) (scale P t x i), norm_sub_rev (P.g i (R z (R x y)))]
  exact sq_triangle _ _ _

theorem diff_sum (x z : Fin n) :
    ∑ y, ∑ i, ‖P.g i (R x (R z y)) - P.g i (R z (R x y))‖^2 ≤
      8*(total P R t x + total P R t z) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ i, ∑ y, 2*(path P R t x z i y + path P R t z x i y) :=
      sum_le_sum fun i _ => sum_le_sum fun y _ => path_diff P R t x z i y
    _ ≤ _ := by
      simp only [← mul_sum, sum_add_distrib]
      linarith [path_sum P R t x z,path_sum P R t z x]

theorem commutation (hs : Separated P) (hI : 0 < (Fintype.card I:ℝ)) (x z : Fin n) :
    mistakes R x z ≤ 8*total P R t x / Fintype.card I +
      8*total P R t z / Fintype.card I := by
  rw [← add_div, le_div_iff₀ hI, ← mul_add]
  apply le_trans _ (diff_sum P R t x z)
  rw [mistakes,sum_mul]
  apply sum_le_sum
  intro y _
  unfold miss
  split
  · rw [zero_mul]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · rename_i h
    rw [one_mul]
    exact hs _ _ h

theorem rows_of_phases (hn : 0 < n) (hL : IsLatin L) (hp : ManyPhases L κ) :
    GoodRows L κ := by
  obtain ⟨J,f,Q,ha,hs⟩ := hp
  have hj : 0 < (Fintype.card J:ℝ) := by
    exact_mod_cast (show 0 < Fintype.card J by have := ha.size; omega)
  obtain ⟨b,hb⟩ := best_base Q hn hL ha
  let U := normalized hL b
  refine ⟨U,fun x => 8*total Q U.row b x / Fintype.card J, ?_, ?_,
    commutation Q U.row b hs hj⟩
  · exact fun x => div_nonneg (mul_nonneg (by norm_num) (total_nonneg ..)) hj.le
  · rw [← sum_div,← mul_sum,div_le_iff₀ hj]
    change 8 * (∑ x, total Q (normalized hL b).row b x) ≤ _
    linarith

end Stability

end

end PerfectCovers
