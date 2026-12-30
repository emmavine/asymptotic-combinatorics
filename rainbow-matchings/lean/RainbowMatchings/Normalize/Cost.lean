module

public import RainbowMatchings.Normalize.Scale

@[expose] public section

/-! Exact product formula for the weight of each coefficient. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Moments Reading Inputs

namespace Normalize

variable {n j m : ℕ} {s : Fin n} {χ : Coloring n}

def cost (n m j : ℕ) := (m.descFactorial j:ℂ) * (2/(n:ℂ))^j *
  weight n (2*j) * weight (n-1) j

theorem next_weight (hj : j ≤ n) :
    weight n (j+1) = weight n j * ((n:ℂ) / (n-j)) := by
  rw [weight,weight,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hj,pow_succ,
    mul_comm ((n:ℂ)-j),div_mul_div_comm]

theorem next_cost (hm : n = 2*m) (hj : j < m) :
    cost n m (j+1) = cost n m j *
      ((1-(2*(j:ℂ)+1)/n)⁻¹ * (1-(j:ℂ)/((n:ℂ)-1))⁻¹) := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast show n ≠ 0 by omega
  have ht : (n:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast show n ≠ 1 by omega)
  have he : (n:ℂ)-2*j = 2*((m:ℂ)-j) := by
    rw [show (n:ℂ) = 2*m by exact_mod_cast hm]
    ring
  have hg : (m:ℂ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj.ne')
  have h₁ : (n:ℂ)-(2*j+1) ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast show n ≠ 2*j+1 by omega)
  have h₂ : (n:ℂ)-1-j ≠ 0 := sub_ne_zero.mpr (by
    rw [← Nat.cast_one (R:=ℂ),← Nat.cast_sub (by omega : 1 ≤ n)]
    exact_mod_cast show n-1 ≠ j by omega)
  rw [cost,cost,show 2*(j+1) = 2*j+1+1 by omega,next_weight (by omega),
    next_weight (by omega : 2*j ≤ n), next_weight (by omega : j ≤ n-1),Nat.descFactorial_succ,
    Nat.cast_mul,Nat.cast_sub hj.le,pow_succ,Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  rw [he]
  have h₃ : 1-(2*(j:ℂ)+1)/n = ((n:ℂ)-(2*j+1))/n := by field_simp
  have h₄ : 1-(j:ℂ)/((n:ℂ)-1) = ((n:ℂ)-1-j)/(n-1) := by field_simp
  rw [h₃,h₄,inv_div,inv_div]
  field_simp

theorem cost_eq (hm : n = 2*m) (hj : j ≤ m) : cost n m j = (D n j:ℂ) := by
  induction j with
  | zero => simp [cost,D,weight]
  | succ j ih =>
    rw [next_cost hm hj, ih (by omega),D,D,prod_range_succ]
    push_cast
    rfl

theorem coefficient (hm : n = 2*m) (hn : 2 ≤ n) (hj : j ≤ m)
    (s : Fin n) (χ : Coloring n) :
    scale n m * (m.choose j * contribution s χ m j) = ((D n j * b s χ j:ℝ):ℂ) := by
  rw [Complex.ofReal_mul,← cost_eq hm hj,cost,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,contribution]
  calc
    _ = (j.factorial:ℂ) * m.choose j * (2/(n:ℂ))^j *
        (scale n m * readFactor n m j) * (b s χ j:ℂ) := by ring
    _ = _ := by rw [scaled_read hm hn hj]; ring

end Normalize

end

end RainbowMatchings
