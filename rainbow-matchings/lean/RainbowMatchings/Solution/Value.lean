module

public import RainbowMatchings.Solution.Adjusted

@[expose] public section

/-! Solving the finite equation with a uniform error. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Equation Real

namespace Solution

variable {L n : ℕ} {a g C R x : ℝ} {f : ℕ → ℝ}

theorem residual_bound (h : Data L a g C R f) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |residual L f a g x| ≤ 1000000*C*R := by
  have hc := h.lower
  have hr := h.pos
  have hq : |Q g 1 - Q g x| ≤ 8 :=
    (abs_sub (Q g 1) (Q g x)).trans (by linarith [small_Q h.small hx,small_Q h.small (Set.right_mem_Icc.mpr zero_le_one)])
  have he : |exp ((x^2-1)/4)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]
    linarith [pow_le_one₀ hx.1 hx.2 (n:=2)]
  have hs : |1+a*(Q g 1-Q g x)| ≤ 9 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul,abs_of_nonneg h.lo]
    linarith [mul_le_mul h.hi hq (abs_nonneg _) zero_le_one]
  rw [residual,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) he).trans
  refine (abs_add_le _ _).trans ?_
  have h₁ := mul_le_mul hs (h.ode hx) (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (mul_le_mul
    (mul_le_mul h.sq hq (abs_nonneg _) hr) (small_P h.small hx) (abs_nonneg _)
      (by positivity)) (h.bound hx) (abs_nonneg _) (by positivity)
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a)]
  linarith [mul_nonneg hc hr]

theorem solution (h : Data L a g C R f) :
    |B L f 1 - exp (-1/4) * (1+a*(13/24+g))| ≤ 1000000*C*R := by
  have hb (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) :
      ‖residual L f a g x‖ ≤ 1000000*C*R := by
    rw [Real.norm_eq_abs]
    exact residual_bound h ⟨hx.1,hx.2.le⟩
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (derivative L f a g t).hasDerivWithinAt) hb
  have hz : adjust L f a g 0 = exp (-1/4) * (1+a*(13/24+g)) := by
    rw [adjust,at_zero h.start,Q,Q]
    norm_num
    ring_nf
    simp
  have ho : adjust L f a g 1 = B L f 1 := by simp [adjust]
  rw [Real.norm_eq_abs,hz,ho] at he
  exact he

end Solution

end

end RainbowMatchings
