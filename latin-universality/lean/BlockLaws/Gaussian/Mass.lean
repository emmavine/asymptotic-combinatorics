module

public import BlockLaws.Gaussian.Skeleton
public import BlockLaws.Gaussian.Factor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Gaussian integral for a real positive definite matrix

The determinant in the total mass comes from the pushforward of product Lebesgue
measure. The remaining one-dimensional factors are identical.
-/

@[expose] public section

namespace BlockLaws.Gaussian
open Matrix MeasureTheory
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The scaled integral follows from Fubini after the linear change of variables. -/
theorem scaled_formula (hA : A.PosDef) : ScaledFormula A := by
  intro b _
  obtain ⟨B, hn, hd, hq⟩ := exists_factor hA
  let g (y : ι → ℝ) := ∏ i, Real.exp (-b * (y i) ^ 2)
  have hc : Continuous g := by
    unfold g
    fun_prop
  have he (x : ι → ℝ) : Real.exp (-b * q A x) = g (toLin' B x) := by
    rw [hq, Finset.mul_sum, Real.exp_sum, toLin'_apply]
  have hg : (∫ y, g y) = Real.sqrt (Real.pi / b) ^ Fintype.card ι := by
    unfold g
    rw [integral_fintype_prod_volume_eq_pow (fun z : ℝ => Real.exp (-b * z ^ 2)),
      integral_gaussian]
  have hm : Measurable (toLin' B) := (toLin' B).continuous_of_finiteDimensional.measurable
  simp_rw [he]
  rw [← integral_map_of_stronglyMeasurable hm hc.stronglyMeasurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hn, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, hd, hg, smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

/-- Both kernels are integrable, with explicit mass control. -/
theorem kernelData (hA : A.PosDef) : KernelData A :=
  kernelData_of_scaled hA.det_pos (scaled_formula hA)

/-- The total mass is strictly positive in every finite dimension. -/
theorem normal_pos (hA : A.PosDef) : 0 < normal A :=
  (kernelData hA).positive

/-- The Gaussian integral in the original coordinates. -/
theorem integral_gaussian_eq (hA : A.PosDef) :
    (∫ x, Real.exp (-q A x / 2)) = normal A :=
  (kernelData hA).main

end
end BlockLaws.Gaussian
