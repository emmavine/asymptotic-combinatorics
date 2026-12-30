module

public import RainbowMatchings.Multiplier.Error

@[expose] public section

/-! The expansion for the population correction after summing against b. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Orders

namespace OrderPoly

theorem evaluated {P : ℕ → Polynomial ℝ} (hP : Multipliers P) (h n L : ℕ) (f : ℕ → ℝ) :
    testSum P h n L f = ∑ j ∈ range (L+1), partialSum h j (n:ℝ)⁻¹ * f j := by
  simp only [testSum,Equation.moment,Finset.sum_div,partialSum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
  rw [(hP r).2 j,inv_pow, div_eq_mul_inv]
  unfold p
  ring

theorem product_estimate : ProductEstimate := by
  intro P hP h C hC
  obtain ⟨U,hU,hu⟩ := uniform_error h
  refine ⟨2*(U*C),by positivity,?_⟩
  intro n L f hn hL hf
  rw [evaluated hP, ← sum_sub_distrib,
    show 2*(U*C)/(n:ℝ)^(h+1) = U*C/(n:ℝ)^(h+1)*2 by ring]
  refine Equation.sum_bound (by positivity) fun j hj => ?_
  have hlj := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← sub_mul,abs_mul]
  refine (mul_le_mul (hu hn (by omega : 16*j ≤ n)) (hf j hlj)
    (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = U*C/(n:ℝ)^(h+1) * (4*(1/16:ℝ))^j := by rw [mul_pow]; ring
    _ ≤ U*C/(n:ℝ)^(h+1) * (1/2:ℝ)^j := by gcongr; norm_num

end OrderPoly

end

end RainbowMatchings
