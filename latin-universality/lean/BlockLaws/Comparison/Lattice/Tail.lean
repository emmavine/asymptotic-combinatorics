module

public import BlockLaws.Comparison.Lattice.Short

@[expose] public section

namespace BlockLaws.Comparison.Lattice

noncomputable section

variable {a : ℕ} {C c J M x : ℝ}

/-- The tail is negligible even after multiplication by the class count. -/
theorem weighted_tail (hx : 1 ≤ x) (hC : 0 < C) (hc : 0 < c)
    (hj : 0 ≤ J) (hM : J ≤ M) (hm : 2*M/c ≤ x) (ha : (a:ℝ) ≤ x^12) :
    J^a * (C * Real.exp (-(c*x^14))) ≤ (16*C/c^2) / x^21 := by
  have hp := zero_lt_one.trans_le hx
  have hM' : M ≤ c/2*x^2 := by
    have hh := (div_le_iff₀ hc).mp hm
    have hx' : x ≤ x^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hx' hc.le]
  have h₁ : J^a ≤ Real.exp ((a:ℝ)*M) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hj (hM.trans (by linarith [Real.add_one_le_exp M])) _
  have h₂ : (a:ℝ)*M + -(c*x^14) ≤ -(c/2*x^14) := by
    have hh := mul_le_mul ha hM' (hj.trans hM) (by positivity)
    linarith
  have h₃ : Real.exp (-(c/2*x^14)) ≤ 4 / ((c/2)^2*x^21) := by
    apply (exp_tail (by positivity : 0 < c/2*x^14)).trans
    rw [mul_pow,← pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 21 ≤ 14*2)) (sq_nonneg _))
  calc
    _ ≤ Real.exp ((a:ℝ)*M) * (C * Real.exp (-(c*x^14))) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = C * Real.exp ((a:ℝ)*M + -(c*x^14)) := by rw [Real.exp_add,mul_left_comm]
    _ ≤ C * (4 / ((c/2)^2*x^21)) :=
      mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr h₂).trans h₃) hC.le
    _ = _ := by field_simp; ring

def errorConstant (C c : ℝ) : ℝ := 1 + C + 16*C/c^2

theorem error_small (hx : 1 ≤ x) (h : 32 * errorConstant C c ≤ x) :
    errorConstant C c / x^21 ≤ 1/32 := by
  have hp := zero_lt_one.trans_le hx
  have hh : x ≤ x^21 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hx (by decide : 1 ≤ 21))
  rw [div_le_iff₀ (by positivity)]
  linarith

end
end BlockLaws.Comparison.Lattice
