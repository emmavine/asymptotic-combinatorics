module

public import LatinPlexes.Fibres.Split

@[expose] public section

/-! Splitting the scaled weight of a lifted diagonal by its base cells. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Pivot Tensor

namespace Fibres

variable {n r k : ℕ} {L : Square n} {D : Finset (Entry (r*n))}

def contribution (t : ℝ) (D : Finset (Entry (r*n))) (c : Cell n) (a : Entry r) : ℝ :=
  ∏ e ∈ fibre D c, (1+t*spike a (slots e))

theorem vanish (h : ¬ ∀ e ∈ D, above L e) (A : Pattern n r) (t : ℝ) :
    (∏ e ∈ D, paint L t A e.1 e.2.1 e.2.2) = 0 := by
  push Not at h
  obtain ⟨e,he,hne⟩ := h
  apply prod_eq_zero he
  unfold above at hne
  simp [paint,hne]

theorem regroup (A : Pattern n r) (t : ℝ) (D : Finset (Entry (r*n))) :
    (∏ e ∈ D, (1 + t * spike (A (cell e)) (slots e))) =
      ∏ c : Cell n, contribution t D c (A c) := by
  rw [← prod_fiberwise D cell]
  refine prod_congr rfl fun c _ => ?_
  unfold contribution fibre
  refine prod_congr rfl fun e he => ?_
  rw [(mem_filter.mp he).2]

theorem r_weight (hr : 1 ≤ r) (h : D ∈ lifted L r k) (t : ℝ) (A : Pattern n r) :
    (r:ℝ)^k * (∏ e ∈ D, paint L t A e.1 e.2.1 e.2.2) =
      ∏ c : Cell n, contribution t D c (A c) := by
  obtain ⟨hcard,_,hs⟩ := mem_lift.mp h
  have he : (∏ e ∈ D, paint L t A e.1 e.2.1 e.2.2) =
      ∏ e ∈ D, (1+t*spike (A (cell e)) (slots e))/(r:ℝ) := by
    refine prod_congr rfl fun e he => ?_
    have h := hs e he
    unfold above at h
    simp only [paint,h,if_true]
    rfl
  rw [he,prod_div_distrib,prod_const,hcard,regroup]
  exact mul_div_cancel₀ _ (by positivity)

theorem weighted (hr : 1 ≤ r) (L : Square n) (k : ℕ) (t : ℝ) (A : Pattern n r) :
    (r:ℝ)^k * permanent (paint L t A) k =
      ∑ D ∈ lifted L r k, ∏ c, contribution t D c (A c) := by
  unfold permanent lifted
  rw [mul_sum,sum_filter]
  refine sum_congr rfl fun D hD => ?_
  split
  next h => exact r_weight hr (mem_filter.mpr ⟨hD,h⟩ : D ∈ lifted L r k) t A
  next h => rw [vanish h,mul_zero]

end Fibres

end

end LatinPlexes
