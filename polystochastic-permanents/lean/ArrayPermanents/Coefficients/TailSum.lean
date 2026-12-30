module

public import ArrayPermanents.Coefficients.Radius
public import ArrayPermanents.Coefficients.ShortWords

@[expose] public section

/-! Uniform estimate after the two short terms have been set aside. -/

namespace ArrayPermanents.Coefficients

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Multi
open NearTransversals (letter axial reading read_retained unordered unordered_card ordering_sum)

variable {d n j k l : ℕ} {w : Weights d n}


variable {α : ℝ}

def tail (w : Weights d n) (k l j : ℕ) :=
  if 3 ≤ j ∧ j ≤ l then (k.choose j:ℂ)*mean w j else 0

theorem separate (hd : 0 < d) (hn : 0 < n) (w : Weights d n) (hl : 2 ≤ l)
    (k j : ℕ) :
    (if j ≤ l then (k.choose j:ℂ) * mean w j else 0) =
      (if j = 0 then 1 else 0) +
      (if j = 2 then (k.choose 2:ℂ) * mean w 2 else 0) + tail w k l j := by
  by_cases hj : 3 ≤ j
  · have h0 : j ≠ 0 := by omega
    have h2 : j ≠ 2 := by omega
    simp [tail,hj,h0,h2]
  interval_cases j
  · simp [tail,mean_zero hn]
  · simp [tail,mean_one hd hn]
  simp [tail,hl]

theorem sector_split (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) (hk : k ≤ n)
    (hl : 2 ≤ l) :
    sector w k l (Bundles.origin d n) =
      1 + (k.choose 2:ℂ) * mean w 2 + ∑ j ∈ range (k+1), tail w k l j := by
  rw [sector_eq hd hn hw hk]
  simp only [separate hd hn w hl,sum_add_distrib,sum_ite_eq',mem_range,Nat.zero_lt_succ,if_true]
  by_cases h : 2 < k + 1
  · rw [if_pos h]
  rw [if_neg h,Nat.choose_eq_zero_of_lt (by omega : k < 2),Nat.cast_zero,zero_mul]

theorem tail_charge (hd : 4 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : 0 < α) (hc : α ≤ cutoff d) (hk : k ≤ n) (hj : j ≤ k) :
    ‖tail w k ⌊α*n⌋₊ j‖ ≤ ((1:ℝ)/2)^j * charge d ^ 4 / (n:ℝ)^(d-2) := by
  unfold tail
  split
  · rename_i h
    obtain ⟨β,hs,hb⟩ := radius hn (by omega : 0 < j) hc h.2 ha
    exact (term_bound hd hs hw h.1 hj hk).trans (geometric_term hd hs hb h.1)
  rw [norm_zero]
  positivity

theorem tail_sum (hd : 4 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : 0 < α) (hc : α ≤ cutoff d) (hk : k ≤ n) :
    ‖∑ j ∈ range (k+1), tail w k ⌊α*n⌋₊ j‖ ≤ 2 * charge d ^ 4 / (n:ℝ)^(d-2) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun j hj => tail_charge hd hn hw ha hc hk (Nat.le_of_lt_succ (mem_range.mp hj)))).trans ?_)
  rw [← sum_div,← sum_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (envelope k) (by positivity)) (by positivity)

end

end ArrayPermanents.Coefficients
