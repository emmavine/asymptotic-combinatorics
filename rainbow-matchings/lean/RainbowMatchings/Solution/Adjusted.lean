module

public import RainbowMatchings.Equation.Polynomial

@[expose] public section

/-! An integrating factor exact through first order. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Equation Real

namespace Solution

variable {L n : ℕ} {a g C R x : ℝ} {f : ℕ → ℝ}

def adjust (L : ℕ) (f : ℕ → ℝ) (a g x : ℝ) :=
  exp ((x^2-1)/4) * (1+a*(Q g 1 - Q g x)) * B L f x

def residual (L : ℕ) (f : ℕ → ℝ) (a g x : ℝ) :=
  exp ((x^2-1)/4) * ((1+a*(Q g 1 - Q g x)) *
    (slope L f x - (-x/2 + a*P g x)*B L f x) +
    a^2*(Q g 1 - Q g x)*P g x*B L f x)

theorem primitive (g x : ℝ) : HasDerivAt (Q g) (P g x) x := by
  have he := (((hasDerivAt_pow 2 x).div_const 2).add
    (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)).add
      ((hasDerivAt_pow 4 x).const_mul (-5/8+g))
  convert he using 1
  · rfl
  unfold P
  push_cast
  norm_num
  ring

theorem derivative (L : ℕ) (f : ℕ → ℝ) (a g x : ℝ) :
    HasDerivAt (adjust L f a g) (residual L f a g x) x := by
  have he := (((hasDerivAt_pow 2 x).sub_const 1).div_const 4).exp
  have hu := ((((primitive g x).const_sub (Q g 1)).const_mul a).const_add 1)
  convert (he.mul hu).mul (Equation.derivative L f x) using 1
  · rfl
  unfold residual
  push_cast
  norm_num
  ring

theorem small_P (hg : |g| ≤ 1) (hx : x ∈ Set.Icc (0:ℝ) 1) : |P g x| ≤ 10 := by
  have hc : |-5/2+4*g| ≤ 7 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hg).1,(abs_le.mp hg).2]
  rw [P]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg hx.1,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [hx.2,pow_le_one₀ hx.1 hx.2 (n:=2),mul_le_mul hc
    (pow_le_one₀ hx.1 hx.2 (n:=3)) (pow_nonneg hx.1 _) (by norm_num)]

theorem small_Q (hg : |g| ≤ 1) (hx : x ∈ Set.Icc (0:ℝ) 1) : |Q g x| ≤ 4 := by
  have hc : |-5/8+g| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hg).1,(abs_le.mp hg).2]
  rw [Q]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,abs_of_nonneg hx.1]
  norm_num
  linarith [pow_le_one₀ hx.1 hx.2 (n:=2),pow_le_one₀ hx.1 hx.2 (n:=3),
    mul_le_mul hc (pow_le_one₀ hx.1 hx.2 (n:=4)) (pow_nonneg hx.1 _) (by norm_num)]

end Solution

end

end RainbowMatchings
