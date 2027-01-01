module

public import BlockLaws.Gaussian.Cube
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cancellation on the fundamental cube

The frequency is a real vector. It is enough for one of its coordinates to be
a nonzero integer, as the remaining one-dimensional factors need no evaluation.
-/

@[expose] public section

namespace BlockLaws.Gaussian
open Matrix MeasureTheory
noncomputable section

/-- At a nonzero integer frequency the exponential primitive has matching endpoints. -/
theorem integral_frequency {w : ℝ} (hw : w ≠ 0) (hint : ∃ z : ℤ, w = (z : ℝ)) :
    (∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (↑(t * w) * Complex.I)) = 0 := by
  let c : ℂ := w * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hw) Complex.I_ne_zero
  have he (t : ℝ) : ↑(t * w) * Complex.I = c * t := by
    rw [Complex.ofReal_mul]
    unfold c
    ring
  have hp : Complex.exp (c * Real.pi) = Complex.exp (c * ↑(-Real.pi)) := by
    obtain ⟨z, rfl⟩ := hint
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨z, ?_⟩
    unfold c
    push_cast
    ring
  simp_rw [he]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (neg_le_self Real.pi_pos.le), integral_exp_mul_complex hc, hp, sub_self, zero_div]

variable {ι : Type} [Fintype ι] {v : ι → ℝ}

/-- The trivial character integrates to the cube volume. -/
theorem integral_character_zero (hv : v = 0) :
    (∫ t in cube ι, Complex.exp (↑(t ⬝ᵥ v) * Complex.I)) =
      (((2 * Real.pi) ^ Fintype.card ι : ℝ) : ℂ) := by
  subst v
  simp only [dotProduct_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    setIntegral_const, cube_volume, Complex.real_smul, mul_one]

/-- Cancellation along a single coordinate kills the full product. -/
theorem integral_character_vanish (i : ι) (hv : v i ≠ 0)
    (hint : ∃ z : ℤ, v i = (z : ℝ)) :
    (∫ t in cube ι, Complex.exp (↑(t ⬝ᵥ v) * Complex.I)) = 0 := by
  have he (t : ι → ℝ) : Complex.exp (↑(t ⬝ᵥ v) * Complex.I) =
      ∏ j, Complex.exp (↑(t j * v j) * Complex.I) := by
    rw [dotProduct, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [he]
  rw [cube_integral_prod (fun j t => Complex.exp (↑(t * v j) * Complex.I))]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (integral_frequency hv hint)

/-- The two identities needed for Fourier inversion. -/
theorem cubeInversion (ι : Type) [Fintype ι] : CubeInversion ι :=
  ⟨integral_character_zero, integral_character_vanish⟩

end
end BlockLaws.Gaussian
