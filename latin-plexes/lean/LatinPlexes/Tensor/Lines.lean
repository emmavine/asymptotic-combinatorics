module

public import LatinPlexes.Tensor.Copy

@[expose] public section

/-! Every axial line has sum one. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Pivot

namespace Tensor

variable {n r : ℕ}

theorem symbol_line (L : Square n) (t : ℝ) (A : Pattern n r) (x y : Fin (r*n)) :
    ∑ z, paint L t A x y z = 1 := by
  rw [sum_copies]
  simp only [paint,base_copies,slot_copies]
  rw [sum_eq_single_of_mem (L (base x) (base y)) (mem_univ _)]
  · simp only [if_true]
    exact sym _ _ _ _
  · intro j _ hj
    simp [Ne.symm hj]

theorem column_line {L : Square n} (hL : IsLatin L) (t : ℝ) (A : Pattern n r)
    (x z : Fin (r*n)) : ∑ y, paint L t A x y z = 1 := by
  obtain ⟨y,hy⟩ := (hL.1 (base x)).surjective (base z)
  rw [sum_copies]
  simp only [paint,base_copies,slot_copies]
  rw [sum_eq_single_of_mem y (mem_univ _)]
  · simp only [hy,if_true]
    exact col _ _ _ _
  · intro j _ hj
    have h : L (base x) j ≠ base z :=
      fun he => hj ((hL.1 (base x)).injective (he.trans hy.symm))
    simp [h]

theorem row_line {L : Square n} (hL : IsLatin L) (t : ℝ) (A : Pattern n r)
    (y z : Fin (r*n)) : ∑ x, paint L t A x y z = 1 := by
  obtain ⟨x,hx⟩ := (hL.2 (base y)).surjective (base z)
  change L x (base y) = base z at hx
  rw [sum_copies]
  simp only [paint,base_copies,slot_copies]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp only [hx,if_true]
    exact row _ _ _ _
  · intro j _ hj
    have h : L j (base y) ≠ base z :=
      fun he => hj ((hL.2 (base y)).injective (he.trans hx.symm))
    simp [h]

theorem stochastic {L : Square n} (hL : IsLatin L) {t : ℝ} (ht : |t| < radius r)
    (A : Pattern n r) : Polystochastic (paint L t A) :=
  ⟨nonnegative L ht A,symbol_line L t A,column_line hL t A,row_line hL t A⟩

end Tensor

end

end LatinPlexes
