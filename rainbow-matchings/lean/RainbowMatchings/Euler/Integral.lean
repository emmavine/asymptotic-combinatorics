module

public import RainbowMatchings.Euler.Defect

@[expose] public section

/-! Solving the approximate differential equation at one by an integrating factor. -/

namespace RainbowMatchings.Euler

open Finset
open scoped BigOperators Classical

noncomputable section

variable {h L : ℕ} {C R : ℝ} {f w : ℕ → ℝ}

open Equation Real

/-- Include the linear term for a uniform indexing of the derivative. -/
def G (h : ℕ) (w : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ range (4*h+2), w (i+1) * x^(i+1)

def radius (h : ℕ) (C : ℝ) : ℝ := ((4*h+2:ℕ):ℝ) * C

def valueCost (h : ℕ) (C : ℝ) : ℝ := exp (2 * radius h C) * (2 * errorCost h C)

lemma valueCost_nonneg (h : ℕ) (hc : 0 ≤ C) : 0 ≤ valueCost h C := by
  have := errorCost_nonneg h hc
  unfold valueCost
  positivity

lemma profile_eq (h : ℕ) (hz : w 1 = 0) : profile h w = fun x => exp (G h w x) := by
  funext x
  rw [G, sum_range_succ']
  simp [profile, hz]

lemma G_zero (h : ℕ) (w : ℕ → ℝ) : G h w 0 = 0 := by simp [G]

lemma G_deriv (h : ℕ) (w : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (G h w) (logSlope h w x) x := by
  unfold G logSlope
  apply HasDerivAt.fun_sum
  intro i _
  have hd := (hasDerivAt_pow (i+1) x).const_mul (w (i+1))
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, ← mul_assoc, mul_comm (w (i+1))] at hd
  exact hd

lemma G_bound (d : Orders.Data h L C R f w) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |G h w x| ≤ radius h C := by
  unfold G
  calc
    _ ≤ ∑ _i ∈ range (4*h+2), C := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      have ht := d.bounded i (mem_range.mp hi)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+1)] at ht
      rw [abs_mul, abs_pow, abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
        ((le_mul_of_one_le_left (abs_nonneg _) (by simp : (1:ℝ) ≤ i+1)).trans ht)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, radius]

def adjusted (h L : ℕ) (w f : ℕ → ℝ) (x : ℝ) :=
  exp (G h w 1 - G h w x) * B L f x

def adjustedSlope (h L : ℕ) (w f : ℕ → ℝ) (x : ℝ) :=
  exp (G h w 1 - G h w x) * (Equation.slope L f x - logSlope h w x * B L f x)

lemma adjusted_deriv (h L : ℕ) (w f : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (adjusted h L w f) (adjustedSlope h L w f x) x := by
  have hd := ((G_deriv h w x).const_sub (G h w 1)).exp
  convert hd.mul (Equation.derivative L f x) using 1
  · rfl
  unfold adjustedSlope
  ring

lemma adjusted_bound (d : Orders.Data h L C R f w) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |adjustedSlope h L w f x| ≤ valueCost h C * R := by
  have he : exp (G h w 1 - G h w x) ≤ exp (2 * radius h C) := by
    apply exp_le_exp.mpr
    have h₁ := abs_le.mp (G_bound d (Set.right_mem_Icc.mpr zero_le_one))
    have h₂ := abs_le.mp (G_bound d hx)
    linarith
  rw [adjustedSlope, abs_mul, abs_of_pos (exp_pos _), valueCost, mul_assoc]
  exact mul_le_mul he (ode d hx) (abs_nonneg _) (exp_pos _).le

theorem at_one (d : Orders.Data h L C R f w) :
    |B L f 1 - exp (G h w 1)| ≤ valueCost h C * R := by
  have hb (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) :
      ‖adjustedSlope h L w f x‖ ≤ valueCost h C * R := by
    rw [Real.norm_eq_abs]
    exact adjusted_bound d ⟨hx.1, hx.2.le⟩
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (adjusted_deriv h L w f t).hasDerivWithinAt) hb
  have h₀ : adjusted h L w f 0 = exp (G h w 1) := by
    rw [adjusted, G_zero, sub_zero, Equation.at_zero d.start, mul_one]
  have h₁ : adjusted h L w f 1 = B L f 1 := by simp [adjusted]
  rw [Real.norm_eq_abs, h₀, h₁] at he
  exact he

end

end RainbowMatchings.Euler
