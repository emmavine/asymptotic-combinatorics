module

public import LatinPlexes.Deficits.Union
public import LatinPlexes.Tensor.Lines

@[expose] public section

/-! Counting omitted pairs using the flat table. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Tensor Fibres

namespace Deficits

variable {n r k h : ℕ} {L : Square n} {S : Finset (Cell n)} {D : Finset (Entry (r*n))}

theorem flat_stochastic (hr : 1 ≤ r) (hL : IsLatin L) :
    Polystochastic (flat L r) := by
  let a : Fin r := ⟨0,hr⟩
  let A : Pattern n r := fun _ => (a,a,a)
  rw [← Tensor.at_zero L A]
  exact stochastic hL (by simpa using Pivot.radius_pos hr) A

theorem unit (hr : 1 ≤ r) (hl : D ∈ lifted L r k) :
    (r:ℝ)^k * (∏ e ∈ D, flat L r e.1 e.2.1 e.2.2) = 1 := by
  obtain ⟨hc,_,ha⟩ := mem_lift.mp hl
  have he : (∏ e ∈ D, flat L r e.1 e.2.1 e.2.2) = ∏ _e ∈ D, 1/(r:ℝ) :=
    prod_congr rfl fun e he => if_pos (ha e he)
  rw [he,prod_const,hc,div_pow,one_pow]
  exact mul_div_cancel₀ _ (by positivity)

theorem bucket_bound (hr : 1 ≤ r) (hL : IsLatin L) {δ : ℝ} (hd : 0 < δ)
    (hu : ∀ i : Fin 3, ∀ a b : Fin (r*n), a ≠ b →
      ((r*n:ℕ) : ℝ) * (∑ D ∈ avoiding (r*n) k i a b,
        ∏ e ∈ D, flat L r e.1 e.2.1 e.2.2) ≤ δ * latinFactor (r*n) k)
    (u : Choice n r) :
    ((r*n:ℕ) : ℝ) * ((bucket L r k u).card : ℝ) ≤ δ * volume n r k := by
  rcases u with ⟨i,x,a,b⟩
  by_cases hab : a = b
  · have hg : bucket L r k (i,x,a,b) = ∅ := by simp [bucket,hab]
    rw [hg,card_empty,Nat.cast_zero,mul_zero]
    unfold volume NearTransversals.latinFactor NearTransversals.falling
    positivity
  let U := avoiding (r*n) k i (copies n r (a,x)) (copies n r (b,x))
  let w (D : Finset (Entry (r*n))) := ∏ e ∈ D, flat L r e.1 e.2.1 e.2.2
  have hsub : bucket L r k (i,x,a,b) ⊆ U := fun _ h => (mem_filter.mp h).2.2
  have hne : copies n r (a,x) ≠ copies n r (b,x) :=
    fun h => hab (congrArg Prod.fst ((copies n r).injective h))
  have hs : ((bucket L r k (i,x,a,b)).card : ℝ) ≤ (r:ℝ)^k * ∑ D ∈ U, w D := by
    calc
      _ = ∑ _D ∈ bucket L r k (i,x,a,b), (1:ℝ) := by simp
      _ = (r:ℝ)^k * ∑ D ∈ bucket L r k (i,x,a,b), w D := by
        rw [mul_sum]
        exact sum_congr rfl (fun D h => (unit hr (mem_filter.mp h).1).symm)
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
        fun D _ _ => prod_nonneg fun e _ => (flat_stochastic hr hL).nonneg _ _ _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [mul_left_comm,volume,mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left (hu i _ _ hne) (by positivity)

end Deficits

end

end LatinPlexes
