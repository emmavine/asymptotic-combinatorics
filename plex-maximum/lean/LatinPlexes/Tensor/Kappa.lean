module

public import LatinPlexes.Tensor.Lines

@[expose] public section

/-! The second moment is independent of the pivots and of the sign. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Pivot

namespace Tensor

variable {n r : ℕ}

def beta (r : ℕ) : ℝ := -1/(2*(r:ℝ))
def alpha (r : ℕ) : ℝ := ((r:ℝ)-1)^3/(2*(r:ℝ))

theorem correction_eq (r : ℕ) :
    correction r = Real.exp (beta r - alpha r) := by
  unfold correction beta alpha
  congr 1
  ring

theorem sym_sq (L : Square n) (t : ℝ) (A : Pattern n r) (x y : Fin (r*n)) :
    ∑ z, paint L t A x y z ^ 2 =
      ∑ k, wt t (A (base x,base y)) (slot x) (slot y) k ^ 2 := by
  rw [sum_copies]
  simp only [paint,base_copies,slot_copies]
  rw [sum_eq_single_of_mem (L (base x) (base y)) (mem_univ _)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

theorem total_sq (L : Square n) (t : ℝ) (A : Pattern n r) :
    (∑ x, ∑ y, ∑ z, paint L t A x y z ^ 2) =
      (n:ℝ)^2 * ((r:ℝ) * (1+(r-1:ℝ)^3*t^2)) := by
  simp_rw [sym_sq L t A]
  rw [sum_copies]
  have h (x : Fin n) :
      (∑ i : Fin r, ∑ y : Fin (r*n), ∑ k,
        wt t (A (x,base y)) i (slot y) k ^ 2) =
      (n:ℝ) * ((r:ℝ) * (1+(r-1:ℝ)^3*t^2)) := by
    conv_lhs => arg 2; ext i; rw [sum_copies]
    simp only [base_copies,slot_copies]
    rw [sum_comm]
    simp [local_square]
  simp only [base_copies,slot_copies,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem exponent (hn : 1 ≤ n) (hr : 1 ≤ r) (L : Square n) (t : ℝ) (A : Pattern n r) :
    -(kappa (paint L t A))/2 = beta r - alpha r * t^2 := by
  unfold kappa beta alpha
  rw [total_sq,Nat.cast_mul]
  field_simp
  ring

end Tensor

end

end LatinPlexes
