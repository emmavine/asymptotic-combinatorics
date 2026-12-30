module

public import ArrayPermanents.Coefficients.Ratio

@[expose] public section

/-! Isolation of the uniform second-order correction. -/

namespace ArrayPermanents.Coefficients

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Multi
open NearTransversals (letter axial reading read_retained unordered unordered_card ordering_sum)

variable {d n j k l : ℕ} {w : Weights d n}


theorem pair_formula (hd : 0 < d) (hn : 2 ≤ n) (hw : Polystochastic w) (k : ℕ) :
    (k.choose 2:ℂ) * mean w 2 - (correction w k:ℂ) =
      (((-1:ℝ)^d * (k.choose 2:ℝ) / (n:ℝ)^(d-1) *
        (ratio n ^ d * (density w - 1/(n:ℝ)) - density w) : ℝ):ℂ) := by
  have he : (n:ℂ)^d = (n:ℂ)^(d-1)*n := by
    rw [← pow_succ,show d-1+1 = d by omega]
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have ht : (n:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  rw [mean_two hd hn hw,correction,choose_two,ratio]
  push_cast
  rw [show -(n:ℂ)/((n:ℂ)-1) = (-1)*((n:ℂ)/((n:ℂ)-1)) by ring,mul_pow,he]
  field_simp

theorem pair_error (hd : 4 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w) (hk : k ≤ n) :
    ‖(k.choose 2:ℂ) * mean w 2 - (correction w k:ℂ)‖ ≤ 3*2^d/(n:ℝ)^(d-2) := by
  have hd' : 0 < d := by omega
  rw [pair_formula hd' hn hw,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (k.choose 2)),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(d-1))]
  refine (mul_le_mul (div_le_div_of_nonneg_right (choose_two_bound hk) (by positivity))
    (scaled_density hd' hn hw) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show (n:ℝ)^(d-1) = (n:ℝ)^(d-2)*n by rw [← pow_succ,show d-2+1 = d-1 by omega]]
  field_simp

end

end ArrayPermanents.Coefficients
