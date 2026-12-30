module

public import RainbowMatchings.Equation.Tests

@[expose] public section

/-! Power tests turn the recurrence into a differential equation. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Filter

namespace Equation

variable {L n d : ℕ} {a g C R : ℝ} {f : ℕ → ℝ}

def B (L : ℕ) (f : ℕ → ℝ) (x : ℝ) := moment L f (fun j => x^j)
def slope (L : ℕ) (f : ℕ → ℝ) (x : ℝ) := moment L f (fun j => (j:ℝ)*x^(j-1))
def curvature (L : ℕ) (f : ℕ → ℝ) := moment L f (fun j => (j:ℝ)*(j-1))

def P (g x : ℝ) := x + 2*x^2 + (-5/2+4*g)*x^3
def Q (g x : ℝ) := x^2/2 + 2*x^3/3 + (-5/8+g)*x^4

theorem derivative (L : ℕ) (f : ℕ → ℝ) (x : ℝ) : HasDerivAt (B L f) (slope L f x) x := by
  unfold B slope moment
  apply HasDerivAt.fun_sum
  intro i _
  exact (hasDerivAt_pow i x).const_mul (f i)

theorem at_zero (h : f 0 = 1) (L : ℕ) : B L f 0 = 1 := by
  rw [B,moment,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [pow_zero,mul_one,h]
  · intro j _ hj
    rw [zero_pow hj,mul_zero]

theorem power_shift (f : ℕ → ℝ) (x : ℝ) (L i : ℕ) :
    moment L f (fun j => x^(j+i)) = x^i * B L f x := by
  rw [B,moment,moment,mul_sum]
  exact sum_congr rfl fun j _ => by rw [pow_add]; ring

theorem Data.ode (h : Data L a g C R f) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |slope L f x - (-x/2 + a*P g x)*B L f x| ≤ 100000*C*R := by
  have H := h.test_bound (fun j => x^j) (fun j => by
    rw [abs_pow,abs_of_nonneg hx.1]
    exact pow_le_pow_left₀ hx.1 (hx.2.trans (by norm_num)) j)
  rw [equation,power_shift,power_shift,power_shift] at H
  convert H using 2
  rw [slope,P]
  ring

theorem Data.bound (h : Data L a g C R f) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |B L f x| ≤ C*2 := by
  rw [B,moment]
  refine sum_bound h.lower fun j hj => ?_
  rw [abs_mul,abs_pow,abs_of_nonneg hx.1]
  refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans ?_
  apply (h.cap j (Nat.le_of_lt_succ (mem_range.mp hj))).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) h.lower

theorem first_shift (f : ℕ → ℝ) (L i : ℕ) :
    moment L f (fun j => ((j+i:ℕ):ℝ)) = slope L f 1 + (i:ℝ)*B L f 1 := by
  simp only [slope,B,moment,one_pow,mul_one,Nat.cast_add,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem at_one (g : ℝ) : P g 1 = 1/2 + 4*g := by rw [P]; ring

theorem Data.second (h : Data L a g C R f) :
    |curvature L f - ((-1/2+a*(1/2+4*g))*slope L f 1 +
      (-1/2+a*(-5/2+12*g))*B L f 1)| ≤ 100000*C*R := by
  have hw (j : ℕ) : |(j:ℝ)| ≤ (2:ℝ)^j := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
  have H := h.test_bound (fun j => (j:ℝ)) hw
  rw [equation,first_shift,first_shift,first_shift] at H
  have he : moment L f (fun j => (j:ℝ)*↑(j-1)) = curvature L f := by
    apply sum_congr rfl
    intro i _
    cases i <;> simp
  rw [he] at H
  convert H using 2
  push_cast
  ring

end Equation

end

end RainbowMatchings
