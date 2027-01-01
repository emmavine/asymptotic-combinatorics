module

public import LatinPlexes.Pivot.Signs

@[expose] public section

/-! The product over all cells and the contribution of a single exceptional cell. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)

namespace Pivot

variable {α : Type*}

variable {ι : Type*} [Fintype ι]

theorem prod_mono {t : ℝ} (ht : 0 ≤ t) (S : ι → Finset α)
    (hs : ∀ i, 0 ≤ block t (S i)) :
    (∏ i, block t (S i)) ≤ ∏ i, block (-t) (S i) :=
  Finset.prod_le_prod₀ (fun i _ => hs i) (fun i _ => mono ht (S i))

theorem prod_large {t : ℝ} (ht : 0 ≤ t) (S : ι → Finset α)
    (hs : ∀ i, 0 ≤ block t (S i)) (i : ι) (hi : 3 ≤ (S i).card) :
    (1+16*t^3) * (∏ j, block t (S j)) ≤ ∏ j, block (-t) (S j) := by
  classical
  rw [← mul_prod_erase _ (fun j => block t (S j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => block (-t) (S j)) (mem_univ i),← mul_assoc]
  exact mul_le_mul (large ht hi)
    (Finset.prod_le_prod₀ (fun j _ => hs j) (fun j _ => mono ht _))
    (prod_nonneg fun j _ => hs j) ((hs i).trans (mono ht _))

theorem prod_small {t : ℝ} (S : ι → Finset α) (h : ∀ i, (S i).card ≤ 2) :
    (∏ i, block t (S i)) =
      (1-t^2)^(univ.filter fun i => (S i).card = 2).card := by
  simp_rw [fun i => small (h i) t]
  rw [← prod_filter,prod_const]

end Pivot

end

end LatinPlexes
