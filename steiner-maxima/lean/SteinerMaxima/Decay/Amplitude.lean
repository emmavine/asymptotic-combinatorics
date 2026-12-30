module

public import SteinerMaxima.Decay.Factors

@[expose] public section

/-! The exponential loss absorbs both the cutoff and the recurrence cost. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Rank

namespace Decay

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {τ α : ℝ} {d m k j i l : ℕ} {H : Site n}

def big : ℝ := 2^8*Real.exp (10^260+1)

lemma big_pos : 0 < big := by unfold big; positivity

variable {h : ℕ}

set_option exponentiation.threshold 300 in
lemma Range.exponent (p : Range n d k h α τ) (hj : 2*j ≤ ⌊α*n⌋₊) :
    -((k-j:ℕ):ℝ)*τ + room (funds n j τ) ≤
      (10^260+1)+(j:ℝ)+(-(n:ℝ)*τ/16) := by
  have he := mul_le_mul_of_nonneg_right (p.slack hj) p.pos
  unfold room funds
  linarith only [he,Nat.cast_nonneg (α:=ℝ) j,mul_nonneg p.posn.le p.pos]

lemma ratio : decay * Real.exp 1 * 16 * Real.exp 1 ≤ 1/2 := by
  have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have hs := pow_le_pow_left₀ (Real.exp_pos 1).le he 2
  unfold decay
  linarith only [hs]

lemma Range.combine (p : Range n d k h α τ) (hj : 2*j ≤ ⌊α*n⌋₊) :
    Real.exp (-((k-j:ℕ):ℝ)*τ) *
        (2^8 * level (funds n j τ) j (16^j)) ≤
      big * (1/2)^j * Real.exp (-(n:ℝ)*τ/16) := by
  have hw := (p.money hj).nonneg
  have := decay_pos
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (level_exp hw (by positivity : 0 ≤ (16:ℝ)^j) j) (by positivity))
      (Real.exp_pos _).le).trans ?_
  calc
    _ = 2^8 * (decay * Real.exp 1 * 16)^j *
        Real.exp (-((k-j:ℕ):ℝ)*τ + room (funds n j τ)) := by
      rw [Real.exp_add,mul_pow (decay * Real.exp 1)]
      ring
    _ ≤ 2^8 * (decay * Real.exp 1 * 16)^j *
        Real.exp ((10^260+1)+(j:ℝ)+(-(n:ℝ)*τ/16)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (p.exponent hj)) (by positivity)
    _ = big * (decay * Real.exp 1 * 16 * Real.exp 1)^j * Real.exp (-(n:ℝ)*τ/16) := by
      rw [Real.exp_add,Real.exp_add,show Real.exp (j:ℝ) = Real.exp 1 ^ j by simp]
      unfold big
      rw [mul_pow (decay * Real.exp 1 * 16)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ratio j) big_pos.le) (by positivity)

end Decay

end

end SteinerMaxima
