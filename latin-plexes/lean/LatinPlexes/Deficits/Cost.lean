module

public import LatinPlexes.Weights
public import LatinPlexes.Upper.Cells

@[expose] public section

/-! The factorial cost of a projection at a fixed deficit. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)

namespace Deficits

variable {n r k h : ℕ} {L : Square n} {S : Finset (Cell n)} {D : Finset (Entry (r*n))}

theorem part (hk : h ≤ r*n) (hs : S ∈ plexes L r (r*n-h)) (i : Fin 3) :
    ∑ x, deficit L r S i x = h := by
  obtain ⟨hc,hb⟩ := Upper.mem.mp hs
  have ha : (∑ x, deficit L r S i x) + S.card = r*n := by
    conv_lhs => rhs; rw [← Upper.total_degree L S i]
    rw [← sum_add_distrib]
    simp [deficit,fun x => Nat.sub_add_cancel (hb i x),mul_comm]
  omega

theorem factorial_bound {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ x ∈ s, (f x).factorial ≤ (∑ x ∈ s, f x).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _))

theorem cost_pos (L : Square n) (r : ℕ) (S : Finset (Cell n)) :
    1 ≤ cost L r S :=
  show 0 < cost L r S from
    prod_pos fun _ _ => prod_pos fun _ _ => Nat.factorial_pos _

theorem cost_bound (hk : h ≤ r*n) (hs : S ∈ plexes L r (r*n-h)) :
    cost L r S ≤ h.factorial^3 := by
  have hu (i : Fin 3) : (∏ x, (deficit L r S i x).factorial) ≤ h.factorial := by
    have H := factorial_bound univ (deficit L r S i)
    rwa [part hk hs i] at H
  calc
    _ ≤ ∏ _i : Fin 3, h.factorial := Finset.prod_le_prod (fun i _ => hu i)
    _ = _ := by simp

theorem large_deficit (hc : cost L r S ≠ 1) :
    ∃ i x, 2 ≤ deficit L r S i x := by
  by_contra! h
  refine hc (prod_eq_one fun i _ => prod_eq_one fun x _ => ?_)
  have := h i x
  rcases show deficit L r S i x = 0 ∨ deficit L r S i x = 1 by omega with hz | hz <;>
    simp [hz]

theorem small_cost (hk : h ≤ r*n) (hs : S ∈ plexes L r (r*n-h)) (hh : h ≤ 1) :
    cost L r S = 1 := by
  have hu := cost_bound hk hs
  have hl := cost_pos L r S
  have hv : h.factorial^3 = 1 := by
    rcases show h = 0 ∨ h = 1 by omega with he | he <;> simp [he]
  omega

end Deficits

end

end LatinPlexes
