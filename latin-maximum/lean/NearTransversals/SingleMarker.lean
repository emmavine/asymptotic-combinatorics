module

public import NearTransversals.SingleLocate
public import NearTransversals.SinglePair
public import NearTransversals.BinomialMode

@[expose] public section

/-! Marker extraction for powers of the symmetric cubic and all allowed numbers of free letters. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n k : ℕ} {P : Plane n → ℂ} {w : Array3 n} {p : Parameters}
    {ρ η : ℝ} {A : Finset (Point n)}

theorem marked_expansion (w : Array3 n) (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (hz : ‖z‖ = 1)
    (x : Plane n) :
    (1+(r:ℂ))^(n/3) * (markedPower w (z*r) x^(n/3) * linear x ^ extra n) =
      ∑ i ∈ range (n/3+1), (z^i * (binWeight (n/3) r i : ℂ)) * partialPower w (n/3-i) x := by
  have h0 : 1 + (r:ℂ) ≠ 0 := by exact_mod_cast (show 1+r ≠ 0 by positivity)
  rw [← mul_assoc,← mul_pow,marked_formula,norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hr,mul_div_cancel₀ _ h0,add_comm,add_pow,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : n-3*(n/3-i) = 3*i+extra n := by unfold extra; omega
  rw [partialPower,he,pow_add,pow_mul,binWeight,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_pow,mul_pow,mul_pow]
  ring

theorem marked_sum (w : Array3 n) (hp : Contour.Poly P) (z : ℂ)
    {r : ℝ} (hr : 0 ≤ r) (hz : ‖z‖ = 1) :
    ∑ i ∈ range (n/3+1), z^i *
      ((binWeight (n/3) r i : ℂ) * pair (partialPower w (n/3-i)) P) =
      (1+(r:ℂ))^(n/3) * pair (fun x => markedPower w (z*r) x^(n/3) * linear x ^ extra n) P := by
  rw [← pair_scale,show (fun x => (1+(r:ℂ))^(n/3) *
      (markedPower w (z*r) x^(n/3) * linear x ^ extra n)) =
    (fun x => ∑ i ∈ range (n/3+1), (z^i * (binWeight (n/3) r i : ℂ)) *
      partialPower w (n/3-i) x) from funext (marked_expansion w z hr hz)]
  rw [pair_sum _ _ _ (fun _ _ => power_poly _ _) hp]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem partial_bound (w : Array3 n) (hp : Contour.Poly P) {M : ℝ} (hm : 0 ≤ M)
    (hu : ∀ ζ : ℂ, ‖pair (fun z => markedPower w ζ z ^ (n/3) * linear z ^ extra n) P‖ ≤ M)
    (hk : k < n/3) :
    ‖pair (partialPower w k) P‖ ≤ ((n/3:ℕ)+1:ℝ)*M := by
  have hj : 0 < n/3-k := Nat.sub_pos_of_lt hk
  let a := fun i => pair (partialPower w (n/3-i)) P
  have he : a (n/3-k) = pair (partialPower w k) P := by
    unfold a
    rw [Nat.sub_sub_self hk.le]
  rw [← he]
  apply marker_bound a hj (Nat.sub_le (n/3) k) hm
  intro z hz
  have hr := markerRadius_pos (n/3) hj
  unfold a
  rw [marked_sum w hp z hr.le hz,norm_mul,norm_pow,
    ← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hu _) (by positivity)

theorem Axes.partial_bound (h : Axes w p A) (hc : Cyclic w) (he : extra n ≤ 1) (hk : k < n/3)
    (g : Gaps p.ε ρ η) (hr : ready ρ η (n/3)) :
    ‖pair (partialPower w k) (rest p.α A)‖ ≤
      ((n/3:ℕ)+1:ℝ)*(capCost n * extraCost ρ η * (1-p.ε/4)^(n/3)) := by
  have hp := capCost_pos n
  have hh := g.cost
  have hl : 0 ≤ 1-p.ε/4 := by linarith [p.tiny]
  exact OneBlock.partial_bound w (rest_poly _ _) (by positivity)
    (h.marked_bound hc he (Nat.zero_lt_of_lt hk) g hr) hk

end

end NearTransversals.OneBlock
