module

public import LatinPlexes.Tensor.Local

@[expose] public section

/-! Indexing the copies and defining a supported deformation. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Pivot

namespace Tensor

variable {n r : ℕ}

@[simp] theorem base_copies (a : Fin r × Fin n) : base (copies n r a) = a.2 := by
  simp [base]

@[simp] theorem slot_copies (a : Fin r × Fin n) : slot (copies n r a) = a.1 := by
  simp [slot]

@[simp] theorem copies_slot (x : Fin (r*n)) : copies n r (slot x,base x) = x := by
  simp [slot,base]

theorem same {x y : Fin (r*n)} (hb : base x = base y) (hs : slot x = slot y) :
    x = y := by
  rw [← copies_slot x,hs,hb,copies_slot]

theorem sum_copies (f : Fin (r*n) → ℝ) :
    ∑ i, f i = ∑ x : Fin n, ∑ i : Fin r, f (copies n r (i,x)) := by
  rw [← (copies n r).sum_comp f,Fintype.sum_prod_type_right]

abbrev Pattern (n r : ℕ) := Cell n → Entry r

def paint (L : Square n) (t : ℝ) (A : Pattern n r) : Array3 (r*n) :=
  fun x y z => if L (base x) (base y) = base z then
    wt t (A (base x,base y)) (slot x) (slot y) (slot z) else 0

theorem at_zero (L : Square n) (A : Pattern n r) :
    paint L 0 A = flat L r := by
  funext x y z
  simp [paint,wt,flat]

theorem supported (L : Square n) {t : ℝ} (ht : |t| < radius r) (A : Pattern n r) :
    Supported L r (paint L t A) := by
  constructor
  · intro x y z hz
    simp [paint,hz]
  · intro x y z
    unfold flat paint
    split
    · exact lower ht _ _ _ _
    · simp

theorem nonnegative (L : Square n) {t : ℝ} (ht : |t| < radius r) (A : Pattern n r)
    (x y z : Fin (r*n)) : 0 ≤ paint L t A x y z := by
  have h : 0 ≤ flat L r x y z := by
    unfold flat
    split <;> positivity
  linarith [(supported L ht A).2 x y z]

end Tensor

end

end LatinPlexes
