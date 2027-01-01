module

public import BlockLaws.Boxes.Arithmetic
public import BlockLaws.Model.Scale

@[expose] public section

namespace BlockLaws.Boxes

noncomputable section

variable {n i j k d : ℕ} {ℓ : Period i j k} {s C c m : ℝ}

def tailConstant (d : ℕ) (C c : ℝ) :=
  2*C*(Nat.factorial (12*d+2) : ℝ) / c^(12*d+2)

theorem tailConstant_pos (d : ℕ) (hC : 0 < C) (hc : 0 < c) : 0 < tailConstant d C c := by
  unfold tailConstant
  positivity

theorem factorial_bound {x : ℝ} (hx : 0 < x) (p : ℕ) :
    Real.exp (-x) ≤ (Nat.factorial p : ℝ) / x^p := by
  have hh := (div_le_iff₀ (by positivity : 0 < (Nat.factorial p:ℝ))).mp
    (Real.pow_div_factorial_le_exp x hx.le p)
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

/-- At fixed dimension, the exponential tail absorbs the full number
    of residues, which is at most the order raised to that dimension. -/
theorem absorb_tail (hs : 1 ≤ s) (hC : 0 < C) (hc : 0 < c) (hm : m ≤ s^(160*d)) :
    C * Real.exp (-(c*s^14)) + m * (C * Real.exp (-(c*s^14))) ≤
      tailConstant d C c / s^21 := by
  let p := 12*d+2
  have hp := zero_lt_one.trans_le hs
  have hh : Real.exp (-(c*s^14)) ≤ (Nat.factorial p:ℝ) / (c^p*s^(160*d+21)) := by
    apply (factorial_bound (by positivity : 0 < c*s^14) p).trans
    rw [mul_pow,← pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs
        (show 160*d+21 ≤ 14*p by unfold p; omega)) (by positivity))
  have hm' : 1+m ≤ 2*s^(160*d) := by linarith [one_le_pow₀ hs (n := 160*d)]
  calc
    _ = (1+m)*(C * Real.exp (-(c*s^14))) := by ring
    _ ≤ 2*s^(160*d)*(C * Real.exp (-(c*s^14))) :=
      mul_le_mul_of_nonneg_right hm' (by positivity)
    _ ≤ 2*s^(160*d)*(C * ((Nat.factorial p:ℝ) / (c^p*s^(160*d+21)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hC.le) (by positivity)
    _ = _ := by
      change _ = (2*C*(Nat.factorial p:ℝ) / c^p) / s^21
      rw [pow_add]
      field_simp
      rw [pow_add]

theorem volume_scale (h : peak ℓ ≤ n) : (volume ℓ:ℝ) ≤ scale n ^ (160 * (i*j*k)) := by
  rw [pow_mul,scale_full]
  exact_mod_cast volume_le ℓ h

end
end BlockLaws.Boxes
