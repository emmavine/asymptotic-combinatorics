module

public import RainbowMatchings.Inputs.Read

@[expose] public section

/-! Cancellation of the unused symbol against the colour factorial. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Moments Reading Inputs

namespace Normalize

variable {n j m : ℕ} {s : Fin n} {χ : Coloring n}

def scale (n m : ℕ) : ℂ := 2 * (((n:ℂ)-1)/n)^m

theorem scale_norm (hn : 2 ≤ n) (m : ℕ) : ‖scale n m‖ ≤ 2 := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [scale,norm_mul,norm_pow,norm_div,Complex.norm_natCast,← Complex.ofReal_natCast n,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith),show ‖(2:ℂ)‖ = 2 by norm_num]
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀
    (div_nonneg (by linarith) (by linarith)) (div_le_one_of_le₀ (by linarith) (by linarith)))

theorem desc_start (hn : 1 ≤ n) (j : ℕ) :
    n.descFactorial (j+1) = n * (n-1).descFactorial j := by
  cases n with
  | zero => omega
  | succ n => rw [Nat.succ_descFactorial_succ]; simp [Nat.mul_comm]

theorem scaled_price (hm : n = 2*m) (hn : 2 ≤ n) (hj : j ≤ m) :
    scale n m * price n m j = weight (n-1) j := by
  have ht : 2*(m:ℂ) = n := by exact_mod_cast hm.symm
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : (((n:ℂ)-1)/n)^m * p n^(m-j) = (((n:ℂ)-1)/n)^j := by
    have hu : ((n:ℂ)-1)/n * p n = 1 := by
      have h := p_ne hn
      rw [show ((n:ℂ)-1)/n = (p n)⁻¹ by rw [p,inv_div],inv_mul_cancel₀ h]
    conv_lhs => arg 1; arg 2; rw [← Nat.sub_add_cancel hj]
    rw [pow_add,mul_right_comm,← mul_pow,hu,one_pow,one_mul]
  have hw : weight n (j+1) = (n:ℂ)^j / (n-1).descFactorial j := by
    rw [weight,desc_start (by omega),Nat.cast_mul,pow_succ]
    field_simp
  rw [scale,price,hw]
  calc
    _ = 2*(m:ℂ)/n * ((((n:ℂ)-1)/n)^m * p n^(m-j)) *
          ((n:ℂ)^j / (n-1).descFactorial j) := by ring
    _ = _ := by
      rw [ht,div_self hn',one_mul,he,div_pow,weight,Nat.cast_sub (by omega),Nat.cast_one]
      field_simp

theorem scaled_read (hm : n = 2*m) (hn : 2 ≤ n) (hj : j ≤ m) :
    scale n m * readFactor n m j = weight n (2*j) * weight (n-1) j := by
  rw [readFactor,mul_left_comm,scaled_price hm hn hj]

end Normalize

end

end RainbowMatchings
