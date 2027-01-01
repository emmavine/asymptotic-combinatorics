module

public import BlockLaws.Residues.Theta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

@[expose] public section

/-!
# Poisson summation on a shifted progression

The variance parameter W of the normalized Gaussian below is 2π times
its variance in the original integer coordinate. The real part of the
classical complex transformation gives the needed shifted identity.
-/

namespace BlockLaws.Residues

open Real

noncomputable section

variable {A W l : ℝ}

def gauss (W x : ℝ) : ℝ := exp (-π * x^2 / W) / sqrt W

theorem gauss_nn (W x : ℝ) : 0 ≤ gauss W x := by unfold gauss; positivity

theorem gauss_summable (hw : 0 < W) (hl : 0 < l) (d : ℝ) :
    Summable (fun k : ℤ => gauss W (l*k-d)) := by
  let A := l^2 / (2*W)
  have ha : 0 < A := by unfold A; positivity
  refine Summable.of_nonneg_of_le (fun _ => gauss_nn _ _) ?_
    ((weight_summable ha).mul_left (exp (π * d^2 / W) / sqrt W))
  intro k
  unfold gauss weight A
  rw [div_mul_eq_mul_div,← exp_add]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  rw [exp_le_exp]
  field_simp
  nlinarith [sq_nonneg (l * (k:ℝ) - 2*d)]

def complexTerm (A z : ℝ) (j : ℤ) : ℂ :=
  (weight A j : ℂ) * Complex.exp (((2 * π * z * j : ℝ) : ℂ) * Complex.I)

theorem term_re (A z : ℝ) (j : ℤ) :
    (complexTerm A z j).re = weight A j * cos (2 * π * z * j) := by
  rw [complexTerm,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem complex_series (ha : 0 < A) (z : ℝ) : Summable (complexTerm A z) := by
  apply Summable.of_norm
  exact (weight_summable ha).congr fun j => by
    rw [complexTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (weight_pos _ _),Complex.norm_exp]
    simp

theorem complex_identity (ha : 0 < A) (z : ℝ) :
    (∑' j, complexTerm A z j) =
      ((1 / sqrt A * ∑' k : ℤ, exp (-π / A * ((k:ℝ) - z)^2) : ℝ) : ℂ) := by
  have he := Complex.tsum_exp_neg_quadratic
    (a := (A:ℂ)) (by simpa using ha) (Complex.I * (z:ℂ))
  refine Eq.trans ?_ (he.trans ?_)
  · apply tsum_congr
    intro j
    rw [complexTerm,weight,Complex.ofReal_exp,← Complex.exp_add]
    push_cast
    congr 1
    ring
  · rw [Complex.ofReal_mul,Complex.ofReal_div,Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le,
      Complex.ofReal_tsum]
    push_cast
    simp only [← mul_assoc Complex.I,← sq Complex.I,Complex.I_sq,neg_one_mul,sub_eq_add_neg]

theorem theta_poisson (ha : 0 < A) (z : ℝ) :
    theta A z = 1 / sqrt A * ∑' k : ℤ, exp (-π / A * ((k:ℝ) - z)^2) := by
  have he := congrArg Complex.re (complex_identity ha z)
  rw [Complex.re_tsum (complex_series ha z),Complex.ofReal_re] at he
  simpa only [theta,term_re] using he

/-- The expected residue profile is a positive sum of Gaussian atoms. -/
theorem periodize (hw : 0 < W) (hl : 0 < l) (d : ℝ) :
    theta (W/l^2) (d/l) = l * ∑' k : ℤ, gauss W (l*k-d) := by
  rw [theta_poisson (by positivity),sqrt_div hw.le,sqrt_sq hl.le,
    ← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro k
  have he : -π / (W/l^2) * ((k:ℝ)-d/l)^2 = -π * (l*(k:ℝ)-d)^2 / W := by
    field_simp
  rw [he,gauss]
  have hs : 0 < sqrt W := sqrt_pos.mpr hw
  field_simp

end
end BlockLaws.Residues
