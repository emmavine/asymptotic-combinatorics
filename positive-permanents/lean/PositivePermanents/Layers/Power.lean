module

public import PositivePermanents.Layers.Split
public import PositivePermanents.Envelope.Sharp

@[expose] public section

/-! An explicit tail bound for a layer of relative weight one over the square root. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Extrema Real

namespace Layers

variable {d n : ℕ} [NeZero n] {a : Labels d n (ZMod n)} {p : ℝ}

omit [NeZero n] in
theorem power (hn : 0 < n) :
    (1-1/√(n:ℝ))^n ≤ 256/(n:ℝ)^2 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := one_le_sqrt.mpr hn'
  have he := Envelope.power (sub_nonneg.mpr (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) hp |>.trans_eq (div_one _))) n
  have hx : (n:ℝ)*(1-1/√(n:ℝ)-1) = -√(n:ℝ) := by
    have hh := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
    field_simp
    linarith
  rw [hx] at he
  refine he.trans ?_
  have h : √(n:ℝ) ≤ 4 * exp (√(n:ℝ)/4) := by
    linarith [Real.add_one_le_exp (√(n:ℝ)/4)]
  have hh := pow_le_pow_left₀ (sqrt_nonneg _) h 4
  rw [mul_pow,← exp_nat_mul,
    show (√(n:ℝ))^4 = (n:ℝ)^2 by rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt (by positivity)],
    show ((4:ℕ):ℝ)*(√(n:ℝ)/4) = √(n:ℝ) by push_cast; ring] at hh
  rw [exp_neg,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

omit [NeZero n] in
theorem small_power (hn : 4 ≤ n) :
    1/√(n:ℝ) ≤ 1-1/√(n:ℝ) ∧ (1/√(n:ℝ))^n ≤ 256/(n:ℝ)^2 := by
  have hh : (2:ℝ) ≤ √(n:ℝ) := le_sqrt_of_sq_le (by norm_num; exact_mod_cast hn)
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hh
  have ha : 1/√(n:ℝ) ≤ 1-1/√(n:ℝ) := by linarith
  exact ⟨ha,(pow_le_pow_left₀ (by positivity) ha _).trans (power (by omega))⟩

end Layers

end

end PositivePermanents
