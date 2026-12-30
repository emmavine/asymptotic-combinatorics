module

public import LatinPlexes.Pivot.Pulse

@[expose] public section

/-! Weights inside one cell and their squared norm. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Pivot

namespace Tensor

variable {r : ℕ}

def wt (t : ℝ) (a : Entry r) (i j k : Fin r) : ℝ :=
  (1 + t * spike a (i,j,k)) / r

theorem lower {t : ℝ} (ht : |t| < radius r) (a : Entry r) (i j k : Fin r) :
    1/(r:ℝ) ≤ 2 * wt t a i j k := by
  unfold wt
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [positive ht a (i,j,k)]) (by positivity)

theorem row (t : ℝ) (a : Entry r) (j k : Fin r) : ∑ i, wt t a i j k = 1 := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  simp only [wt,spike,← sum_div,sum_add_distrib,← mul_sum,← sum_mul,total,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp [hr.ne']

theorem col (t : ℝ) (a : Entry r) (i k : Fin r) : ∑ j, wt t a i j k = 1 := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  simp only [wt,spike,← sum_div,sum_add_distrib,← mul_sum,← sum_mul,total,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp [hr.ne']

theorem sym (t : ℝ) (a : Entry r) (i j : Fin r) : ∑ k, wt t a i j k = 1 := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  simp only [wt,spike,← sum_div,sum_add_distrib,← mul_sum,total,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp [hr.ne']

theorem local_square (t : ℝ) (a : Entry r) :
    (∑ i, ∑ j, ∑ k, wt t a i j k ^ 2) = (r:ℝ) * (1+(r-1:ℝ)^3*t^2) := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.1.isLt
  have h (i j k : Fin r) : wt t a i j k ^ 2 =
      (1 + 2*t*(pulse a.1 i*pulse a.2.1 j*pulse a.2.2 k)
        + t^2*(pulse a.1 i^2*pulse a.2.1 j^2*pulse a.2.2 k^2)) / (r:ℝ)^2 := by
    unfold wt spike
    rw [div_pow]
    ring
  simp only [h,← sum_div,sum_add_distrib,← mul_sum,← sum_mul,total,squares,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

end Tensor

end

end LatinPlexes
