module

public import RainbowMatchings.Normalize.Cost

@[expose] public section

/-! The normalized count is exactly the value of the series at one. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Moments Reading Inputs

namespace Normalize

variable {n j m : ℕ} {s : Fin n} {χ : Coloring n}

theorem at_one (hm : n = 2*m) (hn : 2 ≤ n) (h : Factorization s χ) :
    scale n m * Circle.value s χ m 1 = (ratio s χ m:ℂ) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast show n ≠ 0 by omega
  rw [Inputs.at_one hm h,mul_left_comm,scaled_read hm hn le_rfl,← hm,
    weight,weight,Nat.descFactorial_self,Nat.cast_sub (by omega),Nat.cast_one,ratio,reference]
  push_cast
  have hp : (n:ℂ)^n = ((n:ℂ)^2)^m := by
    conv_lhs => arg 2; rw [hm]
    rw [pow_mul]
  rw [hp,div_pow]
  field_simp

def series (s : Fin n) (χ : Coloring n) (m : ℕ) (z : ℂ) :=
  ∑ j ∈ Finset.range (m+1), z^j * ((D n j * b s χ j:ℝ):ℂ)

theorem identity (hm : n = 2*m) (hn : 2 ≤ n) (h : Factorization s χ) (z : ℂ) :
    scale n m * Circle.value s χ m z = series s χ m z := by
  rw [polynomial hm h,Finset.mul_sum,series]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← coefficient hm hn (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) s χ]
  ring

theorem finite_sum (hm : n = 2*m) (hn : 2 ≤ n) (h : Factorization s χ) :
    ratio s χ m = ∑ j ∈ Finset.range (m+1), D n j * b s χ j := by
  have H := (at_one hm hn h).symm.trans (identity hm hn h 1)
  apply Complex.ofReal_injective
  simpa only [series,one_pow,one_mul,Complex.ofReal_sum] using H

end Normalize

end

end RainbowMatchings
