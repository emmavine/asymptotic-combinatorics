module

public import RainbowMatchings.Solution.Value

@[expose] public section

/-! Recovering the two moments in the first correction. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Equation Real

namespace Solution

variable {L n : ℕ} {a g C R x : ℝ} {f : ℕ → ℝ}

theorem first_error (h : Data L a g C R f) (hr : R ≤ a) :
    |slope L f 1 + B L f 1 / 2| ≤ 110000*C*a := by
  have hc := h.lower
  have ha := h.lo
  have hx := Set.right_mem_Icc.mpr (zero_le_one' ℝ)
  have he := h.ode hx
  have hs : |a * P g 1 * B L f 1| ≤ a * 10 * (C*2) := by
    rw [abs_mul,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (small_P h.small hx) ha)
      (h.bound hx) (abs_nonneg _) (by positivity)
  have ht := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 100000*C)
  rw [abs_le] at he hs ⊢
  constructor <;> linarith [mul_nonneg ha hc]

theorem slope_bound (h : Data L a g C R f) (hr : R ≤ a) :
    |slope L f 1| ≤ 120000*C := by
  have ht := first_error h hr
  have hc := h.lower
  have hb := h.bound (Set.right_mem_Icc.mpr (zero_le_one' ℝ))
  rw [abs_le] at ht hb ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left h.hi hc]

theorem second_error (h : Data L a g C R f) (hr : R ≤ a) :
    |curvature L f + (slope L f 1 + B L f 1) / 2| ≤ 1000000*C*a := by
  have hc := h.lower
  have ha := h.lo
  have h₁ : |1/2+4*g| ≤ 5 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h.small).1,(abs_le.mp h.small).2]
  have h₂ : |-5/2+12*g| ≤ 15 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h.small).1,(abs_le.mp h.small).2]
  have hb := h.bound (Set.right_mem_Icc.mpr (zero_le_one' ℝ))
  have hs := slope_bound h hr
  have h₃ : |a*(1/2+4*g)*slope L f 1| ≤ a*5*(120000*C) := by
    rw [abs_mul,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ ha) hs (abs_nonneg _) (by positivity)
  have h₄ : |a*(-5/2+12*g)*B L f 1| ≤ a*15*(C*2) := by
    rw [abs_mul,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₂ ha) hb (abs_nonneg _) (by positivity)
  have he := h.second
  rw [abs_le] at he h₃ h₄ ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left hr hc,mul_nonneg ha hc]

def shiftValue (L : ℕ) (f : ℕ → ℝ) :=
  (3*curvature L f + 2*slope L f 1)/2

theorem shift_close (h : Data L a g C R f) (hr : R ≤ a) :
    |shiftValue L f + 7/8 * B L f 1| ≤ 2000000*C*a := by
  have he := first_error h hr
  have hs := second_error h hr
  rw [abs_le] at he hs ⊢
  unfold shiftValue
  constructor <;> linarith [mul_nonneg h.lower h.lo]

theorem value_close (h : Data L a g C R f) (hr : R ≤ a) :
    |B L f 1 - exp (-1/4)| ≤ 2000000*C*a := by
  have he := solution h
  have hc := h.lower
  have ha := h.lo
  have hs : |exp (-1/4)*a*(13/24+g)| ≤ a*2 := by
    have hu : |13/24+g| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp h.small).1,(abs_le.mp h.small).2]
    rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg ha]
    exact mul_le_mul (mul_le_of_le_one_left ha (exp_le_one_iff.mpr (by norm_num))) hu
      (abs_nonneg _) ha
  rw [abs_le] at he hs ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left hr hc,mul_le_mul_of_nonneg_right h.Cge ha]

theorem corrected (h : Data L a g C R f) (hr : R ≤ a) :
    |B L f 1 + a * shiftValue L f - exp (-1/4) * (1+a*(-1/3+g))| ≤ 5000000*C*R := by
  have he := solution h
  have hb := mul_le_mul_of_nonneg_left (value_close h hr) h.lo
  have hs := mul_le_mul_of_nonneg_left (shift_close h hr) h.lo
  rw [← abs_of_nonneg h.lo,← abs_mul] at hb hs
  simp only [abs_of_nonneg h.lo] at hb hs
  rw [abs_le] at he hb hs ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left h.sq h.lower, mul_nonneg h.lower h.pos]

end Solution

end

end RainbowMatchings
