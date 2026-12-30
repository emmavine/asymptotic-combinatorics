module

public import SteinerMaxima.Decay.Param
public import SteinerMaxima.Spectrum.Prefix

@[expose] public section

/-! Bounds on factorial ratios and the axial powers. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Rank

namespace Decay

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {τ α : ℝ} {d m k j i l : ℕ} {H : Site n}

lemma normalized (hn : 0 < (n:ℝ)) (hk : k ≤ n) (j : ℕ) :
    ‖(k.descFactorial j:ℂ)/(n:ℂ)^j‖ ≤ 1 := by
  rw [norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast,div_le_one (by positivity)]
  exact_mod_cast (Nat.descFactorial_le_pow k j).trans (Nat.pow_le_pow_left hk j)

lemma denominator (hn : 0 < (n:ℝ)) (hl : n ≤ 2*(m+1-i)) :
    ‖Read.factor n m i‖ ≤ 2^i := by
  have hp : (n:ℝ)^i ≤ 2^i*(m.descFactorial i:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left hl i).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial m i))
  have hd : 0 < (m.descFactorial i:ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hp) (by positivity)
  rw [Read.factor,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast,
    div_le_iff₀ hd]
  exact hp

variable {h : ℕ}

lemma Range.test (p : Range n d k h α τ) (hi : i ≤ 4*j) :
    ‖Spectrum.test n (n-h) ⌊α*n⌋₊ i‖ ≤ 16^j := by
  rw [Spectrum.test]
  split
  next hil =>
    have := p.width
    have := p.cut
    have := p.count
    refine (denominator p.posn (by omega)).trans ?_
    rw [show (16:ℝ) = 2^4 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hi
  next => rw [norm_zero]; positivity

lemma power {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (j : ℕ) :
    ‖((1-a:ℝ):ℂ)^j‖ ≤ Real.exp (-(j:ℝ)*a) := by
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb),
    neg_mul,← mul_neg,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hb) (by linarith only [Real.add_one_le_exp (-a)]) j

lemma unit {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (j : ℕ) : ‖((1-a:ℝ):ℂ)^j‖ ≤ 1 := by
  exact (power ha hb j).trans (Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))

end Decay

end

end SteinerMaxima
