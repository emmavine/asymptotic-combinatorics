module

public import RainbowMatchings.Equation.Setting

@[expose] public section

/-! A bound for the truncated defect, including the last four indices. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Filter

namespace Equation

variable {L n d : ℕ} {a g C R : ℝ} {f : ℕ → ℝ}

theorem Data.defect_bound (h : Data L a g C R f) (j : ℕ) :
    |defect a g (cut L f) j| ≤ 50000*C*(1/4:ℝ)^j*R := by
  have hc := h.lower
  have hr := h.pos
  by_cases hj : j < L
  · have eq : defect a g (cut L f) j = defect a g f j := by
      simp only [defect,step,back,cut,if_pos (show j+1 ≤ L by omega),
        if_pos (show j-1 ≤ L by omega),if_pos (show j-2 ≤ L by omega),
        if_pos (show j-3 ≤ L by omega)]
    rw [eq]
    refine (h.recurrence j hj.le).trans ?_
    have hp : (1/16:ℝ)^j ≤ (1/4:ℝ)^j := by gcongr; norm_num
    have hC : C ≤ 50000*C := by linarith
    gcongr
  · have cut0 : cut L f (j+1) = 0 := if_neg (by omega)
    rw [defect,cut0,mul_zero,zero_sub,abs_neg]
    have hlow : (1/16:ℝ)^j ≤ (1/4:ℝ)^j*R := by
      rw [show (1/16:ℝ) = 1/4*(1/4) by norm_num,mul_pow]
      exact mul_le_mul_of_nonneg_left (h.large j (by omega)) (by positivity)
    apply le_trans (b := 50000 * (C * (1/16:ℝ)^j))
    swap
    · convert mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 50000*C) using 1 <;> ring
    have h₁ : |-1/2+a| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h.lo,h.hi]
    have h₂ : |2*a| ≤ 2 := by rw [abs_le]; constructor <;> linarith [h.lo,h.hi]
    have h₃ : |(-5/2+4*g)*a| ≤ 7 := by
      have ht := abs_le.mp h.small
      rw [abs_mul,abs_of_nonneg h.lo]
      exact (mul_le_mul (by rw [abs_le]; constructor <;> linarith : |-5/2+4*g| ≤ 7)
        h.hi h.lo (by norm_num)).trans (by norm_num)
    rw [step]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul (_+a),abs_mul (2*a),abs_mul ((-5/2+4*g)*a)]
    linarith [show 0 ≤ C*(1/16:ℝ)^j by positivity, mul_le_mul h₁ (h.shift j 1 (by decide)) (abs_nonneg _) (by norm_num),
      mul_le_mul h₂ (h.shift j 2 (by decide)) (abs_nonneg _) (by norm_num),
      mul_le_mul h₃ (h.shift j 3 (by decide)) (abs_nonneg _) (by norm_num)]

theorem half_sum (K : ℕ) : ∑ j ∈ range K, (1/2:ℝ)^j ≤ 2 := by
  have he := geom_sum_mul (1/2:ℝ) K
  linarith [show 0 ≤ (1/2:ℝ)^K by positivity]

theorem sum_bound {K : ℕ} {u : ℕ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hu : ∀ j ∈ range K, |u j| ≤ M * (1/2:ℝ)^j) :
    |∑ j ∈ range K, u j| ≤ M * 2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hu).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (half_sum K) hm

theorem Data.test_bound (h : Data L a g C R f) (w : ℕ → ℝ)
    (hw : ∀ j, |w j| ≤ (2:ℝ)^j) :
    |∑ j ∈ range (L+4), defect a g (cut L f) j * w j| ≤ 100000*C*R := by
  have hc := h.lower
  have hr := h.pos
  rw [show 100000*C*R = (50000*C*R)*2 by ring]
  refine sum_bound (by positivity) fun j _ => ?_
  rw [abs_mul]
  refine (mul_le_mul (h.defect_bound j) (hw j) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show (1/2:ℝ) = 1/4*2 by norm_num,mul_pow]
  ring

end Equation

end

end RainbowMatchings
