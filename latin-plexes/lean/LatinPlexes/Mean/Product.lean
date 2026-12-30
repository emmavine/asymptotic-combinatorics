module

public import LatinPlexes.Fibres.Weight
public import LatinPlexes.Tensor.Kappa

@[expose] public section

/-! Independent choices of pivots and the normalized sum over all diagonals. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Pivot Tensor Fibres

namespace Mean

variable {n r k : ℕ} {L : Square n} {D : Finset (Entry (r*n))}

def normal (L : Square n) (r k : ℕ) (b t : ℝ) : ℝ :=
  (∑ D ∈ lifted L r k, product t D) / (b * volume n r k)

theorem choices (n r : ℕ) : (Fintype.card (Pattern n r) : ℝ) =
    ∏ _c : Cell n, (r:ℝ)^3 := by
  simp [Pattern,Cell,NearTransversals.Entry,Fintype.card_fun]
  ring

theorem choices_pos (n : ℕ) (hr : 1 ≤ r) :
    0 < (Fintype.card (Pattern n r) : ℝ) := by
  rw [choices]
  exact prod_pos fun _ _ => by positivity

theorem single (h : D ∈ lifted L r k) (t : ℝ) :
    (∑ A : Pattern n r, ∏ c, contribution t D c (A c)) =
      (Fintype.card (Pattern n r) : ℝ) * product t D := by
  rw [← Fintype.prod_sum (κ:=fun _ : Cell n => Entry r) (contribution t D),choices]
  unfold product
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun c _ => expand (free h c) t

theorem unnormalized (hr : 1 ≤ r) (L : Square n) (k : ℕ) (t : ℝ) :
    (r:ℝ)^k * (∑ A : Pattern n r, permanent (paint L t A) k) =
      (Fintype.card (Pattern n r) : ℝ) * ∑ D ∈ lifted L r k, product t D := by
  rw [mul_sum,mul_sum]
  simp_rw [weighted hr]
  rw [sum_comm]
  exact sum_congr rfl (fun D hD => single hD t)

theorem identity (hr : 1 ≤ r) (L : Square n) (k : ℕ) (b t : ℝ) :
    (∑ A : Pattern n r, permanent (paint L t A) k / (b * latinFactor (r*n) k)) =
      (Fintype.card (Pattern n r) : ℝ) * normal L r k b t := by
  rw [← sum_div,normal,← mul_div_assoc,← unnormalized hr]
  unfold volume
  rw [mul_left_comm b,mul_div_mul_left _ _ (by positivity : (r:ℝ)^k ≠ 0)]

end Mean

end

end LatinPlexes
