module

public import BlockLaws.Comparison.Lattice.Statement

@[expose] public section

namespace BlockLaws.Comparison.Lattice

noncomputable section

variable {a b x y r t e s : ℝ}

theorem translate_exp (he : 0 ≤ e) (h : |y-x| ≤ e) (hu : e ≤ 1) (r : ℝ) (hr : 0 ≤ r) :
    |Real.exp (-y/2) / r - Real.exp (-x/2) / r| ≤ e * (Real.exp (-x/2) / r) := by
  have hd : |-(y-x)/2| ≤ e/2 := by
    rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
  have hb := Real.abs_exp_sub_one_le (hd.trans (show e/2 ≤ 1 by linarith))
  have hs : |Real.exp (-(y-x)/2) - 1| ≤ e := by linarith
  have heq : Real.exp (-y/2) / r - Real.exp (-x/2) / r =
      (Real.exp (-(y-x)/2)-1) * (Real.exp (-x/2) / r) := by
    rw [sub_mul,one_mul,← mul_div_assoc,← Real.exp_add,show -(y-x)/2 + -x/2 = -y/2 by ring]
  rw [heq,abs_mul,abs_of_nonneg (show 0 ≤ Real.exp (-x/2)/r by positivity)]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

theorem translate_point (he : 0 ≤ e) (hu : e ≤ 1/2) (hr : 0 ≤ r)
    (hx : |x-r| ≤ e*r) (hy : |y-t| ≤ e*t) (hd : |t-r| ≤ e*r) :
    |y-x| ≤ 8*e*x := by
  have h₁ : r ≤ 2*x := by linarith [(abs_le.mp hx).1,mul_le_mul_of_nonneg_right hu hr]
  have h₂ : t ≤ 2*r := by linarith [(abs_le.mp hd).2,mul_le_mul_of_nonneg_right hu hr]
  have hb := abs_sub_le y t x
  have hc := abs_sub_le t r x
  rw [abs_sub_comm r x] at hc
  linarith [mul_le_mul_of_nonneg_left h₁ he,mul_le_mul_of_nonneg_left h₂ he]

theorem min_point (he : 0 ≤ e) (hu : e ≤ 1/2) (hr : 0 ≤ r) (hrt : r ≤ t)
    (hx : |x-r| ≤ e*r) (hy : |y-t| ≤ e*t) :
    (1-4*e)*x ≤ min x y := by
  have h₁ : r ≤ 2*x := by linarith [(abs_le.mp hx).1,mul_le_mul_of_nonneg_right hu hr]
  have hx0 : 0 ≤ x := by linarith
  apply le_min
  · linarith [mul_nonneg he hx0]
  · have hh := mul_le_mul_of_nonneg_left hrt (show 0 ≤ 1-e by linarith)
    linarith [(abs_le.mp hx).2,(abs_le.mp hy).1,mul_le_mul_of_nonneg_left h₁ he]

theorem normalize_common (he : 0 ≤ e) (hu : e ≤ 1/32) (hx : 0 ≤ x) (hy : y ≤ 1)
    (hl : 1-e ≤ y) (hd : |y-x| ≤ 8*e*x) : |x-1| ≤ 17*e := by
  obtain ⟨hl',hu'⟩ := abs_le.mp hd
  have h₂ : x ≤ 2 := by linarith [mul_le_mul_of_nonneg_right hu hx]
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₂ he]

theorem outer_radius (hs : 3 ≤ s) (h : x ≤ (s^7)^2/4) (hd : |y-x| ≤ 1/s^21) :
    y ≤ (s^7)^2 := by
  have hm : 1 ≤ s^21 := one_le_pow₀ (by linarith)
  have hn := (div_le_one (show 0 < s^21 by linarith)).mpr hm
  have hh : 3 ≤ s^7 := hs.trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ s by linarith) (by decide : 1 ≤ 7)))
  nlinarith [(abs_le.mp hd).2]

theorem inner_radius (hs : 3 ≤ s) (h : x ≤ (1/3*s^7)^2) (hd : |y-x| ≤ 1/s^21) :
    y ≤ (s^7)^2/4 := by
  have hm : 1 ≤ s^21 := one_le_pow₀ (by linarith)
  have hn := (div_le_one (show 0 < s^21 by linarith)).mpr hm
  have hh : 3 ≤ s^7 := hs.trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ s by linarith) (by decide : 1 ≤ 7)))
  nlinarith [(abs_le.mp hd).2]

end
end BlockLaws.Comparison.Lattice
