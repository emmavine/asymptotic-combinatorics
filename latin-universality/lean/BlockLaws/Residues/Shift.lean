module

public import BlockLaws.Residues.Poisson

@[expose] public section

/-!
# Displacing the mean and changing the variance

For large moduli an absolute approximation can be too weak. Pairing
opposite indices gives a relative lower bound at the integer just
below the mean. A separate estimate controls the variance correction.
-/

namespace BlockLaws.Residues

open Real

noncomputable section

variable {W l A r : ℝ}

theorem gauss_pair (W x d : ℝ) :
    2 * exp (-π * d^2 / W) * gauss W x ≤ gauss W (x-d) + gauss W (-x-d) := by
  let t := 2 * π * x * d / W
  have he : 2 ≤ exp t + exp (-t) := by linarith [add_one_le_exp t, add_one_le_exp (-t)]
  have split₁ : gauss W (x-d) = exp t * exp (-π * d^2 / W) * gauss W x := by
    unfold gauss t
    rw [← mul_div_assoc, ← exp_add, ← exp_add]
    congr 2
    ring
  have split₂ : gauss W (-x-d) = exp (-t) * exp (-π * d^2 / W) * gauss W x := by
    unfold gauss t
    rw [← mul_div_assoc, ← exp_add, ← exp_add]
    congr 2
    ring
  rw [split₁,split₂,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (exp_pos _).le) (gauss_nn _ _)

theorem theta_displaced (hw : 0 < W) (hl : 0 < l) (d : ℝ) :
    exp (-π * d^2 / W) * theta (W/l^2) 0 ≤ theta (W/l^2) (d/l) := by
  let f (k : ℤ) := gauss W (l*k-d)
  let g (k : ℤ) := gauss W (l*k)
  have hf : Summable f := gauss_summable hw hl d
  have hg : Summable g := by simpa [g] using gauss_summable hw hl 0
  have hf' : Summable (fun k : ℤ => f (-k)) := hf.comp_injective neg_injective
  have hs : (∑' k : ℤ, f (-k)) = ∑' k, f k := (Equiv.neg ℤ).tsum_eq f
  have hb (k : ℤ) : 2 * exp (-π * d^2 / W) * g k ≤ f k + f (-k) := by
    simpa [g,f] using gauss_pair W (l*(k:ℝ)) d
  have h := (hg.mul_left _).tsum_le_tsum hb (hf.add hf')
  rw [tsum_mul_left,hf.tsum_add hf',hs] at h
  have he : theta (W/l^2) 0 = l * ∑' k, g k := by
    simpa [g] using periodize hw hl 0
  rw [he,periodize hw hl d, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by change _ ≤ ∑' k, f k; linarith) hl.le

theorem near_mean (hw : 0 < W) (hl : 0 < l) (μ : ℝ) :
    (1 - π/W) * theta (W/l^2) 0 ≤ theta (W/l^2) ((μ - ⌊μ⌋) / l) := by
  have h₁ := Int.floor_le μ
  have h₂ := Int.lt_floor_add_one μ
  have he : (μ - ⌊μ⌋)^2 ≤ (1:ℝ) := by nlinarith
  refine le_trans ?_ (theta_displaced hw hl _)
  apply mul_le_mul_of_nonneg_right _ (theta_zero_nn _)
  refine le_trans ?_ (add_one_le_exp _)
  have h : π * (μ - ⌊μ⌋)^2 / W ≤ π / W := by
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right pi_pos.le he) hw.le
  rw [neg_mul,neg_div]
  linarith

theorem exponential_variation {x : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) :
    |exp (-x) - exp (-(r*x))| ≤ 2*(r-1) * exp (-(x/2)) := by
  have hle : exp (-(r*x)) ≤ exp (-x) := exp_le_exp.mpr
    (neg_le_neg (le_mul_of_one_le_left hx hr))
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hs : 1 - exp (-((r-1)*x)) ≤ (r-1)*x := by
    linarith [add_one_le_exp (-((r-1)*x))]
  have hh : x ≤ 2 * exp (x/2) := by linarith [add_one_le_exp (x/2)]
  calc
    _ = exp (-x) * (1 - exp (-((r-1)*x))) := by
      rw [mul_sub,mul_one,← exp_add]
      congr 2
      ring
    _ ≤ exp (-x) * ((r-1)*x) := mul_le_mul_of_nonneg_left hs (exp_pos _).le
    _ ≤ exp (-x) * ((r-1)*(2 * exp (x/2))) := by gcongr
    _ = _ := by
      rw [show -(x/2) = -x + x/2 by ring,exp_add]
      ring

theorem variance_shift (ha : 0 < A) (hr : 1 ≤ r) (z : ℝ) :
    |theta A z - theta (r*A) z| ≤ 2*(r-1) * theta (A/2) 0 := by
  have ha' : 0 < r*A := by positivity
  have hs := theta_summable ha z
  have ht := theta_summable ha' z
  unfold theta
  rw [← hs.tsum_sub ht, show (∑' j, weight (A/2) j * cos (2 * π * 0 * j)) =
    ∑' j, weight (A/2) j by simp,← tsum_mul_left]
  refine tsum_abs_le (hs.sub ht) ((weight_summable (by positivity)).mul_left _) ?_
  intro j
  simp only [Pi.sub_apply,← sub_mul,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ?_
  unfold weight
  rw [show -π * A * (j:ℝ)^2 = -(π*A*(j:ℝ)^2) by ring,
      show -π * (r*A) * (j:ℝ)^2 = -(r*(π*A*(j:ℝ)^2)) by ring,
      show -π * (A/2) * (j:ℝ)^2 = -((π*A*(j:ℝ)^2)/2) by ring]
  exact exponential_variation (by positivity) hr

end
end BlockLaws.Residues
