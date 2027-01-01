module

public import BlockLaws.Gaussian.Statement

/-!
# Reduction to a scaled Gaussian formula

The integral comparison uses the full Gaussian and a wider Gaussian. A single
change-of-variables identity gives the integrability and the masses of both.
-/

@[expose] public section

namespace BlockLaws.Gaussian
open Matrix MeasureTheory
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The scaled formula is independent of the cube. -/
def ScaledFormula (A : Matrix ι ι ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → (∫ x, Real.exp (-b * q A x)) =
    Real.sqrt (Real.pi / b) ^ Fintype.card ι / Real.sqrt A.det

/-- The two Gaussian kernels needed to compare a cube integral to its main term. -/
structure KernelData (A : Matrix ι ι ℝ) : Prop where
  positive : 0 < normal A
  main : (∫ x, Real.exp (-q A x / 2)) = normal A
  integrable : Integrable fun x => Real.exp (-q A x / 2)
  wider : Integrable fun x => Real.exp (-q A x / 4)
  mass_le : (∫ x, Real.exp (-q A x / 4)) ≤ (2 : ℝ) ^ Fintype.card ι * normal A

private theorem integrable_of_mass_pos {f : (ι → ℝ) → ℝ} (h : 0 < ∫ x, f x) :
    Integrable f := by
  by_contra hn
  exact h.ne' (integral_undef hn)

/-- Evaluate at scales one half and one quarter. -/
theorem kernelData_of_scaled (hdet : 0 < A.det) (h : ScaledFormula A) : KernelData A := by
  have hp : 0 < normal A := by
    unfold normal
    positivity
  have hmain : (∫ x, Real.exp (-q A x / 2)) = normal A := by
    have ht (x : ι → ℝ) : -q A x / 2 = -(1 / 2 : ℝ) * q A x := by ring
    simp_rw [ht]
    rw [h _ (by norm_num), normal, show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  have hw : (∫ x, Real.exp (-q A x / 4)) =
      Real.sqrt (4 * Real.pi) ^ Fintype.card ι / Real.sqrt A.det := by
    have ht (x : ι → ℝ) : -q A x / 4 = -(1 / 4 : ℝ) * q A x := by ring
    simp_rw [ht]
    rw [h _ (by norm_num), show Real.pi / (1 / 4) = 4 * Real.pi by ring]
  refine ⟨hp, hmain, integrable_of_mass_pos (hmain.symm ▸ hp),
    integrable_of_mass_pos ?_, ?_⟩
  · rw [hw]
    positivity
  · have hs : Real.sqrt (4 * Real.pi) ≤ 2 * Real.sqrt (2 * Real.pi) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith [Real.pi_pos]
    rw [hw, normal, ← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs _) (Real.sqrt_nonneg _)

/-- Combining the analytic and arithmetic parts gives all the matrix estimates. -/
theorem estimates_of_scaled (hdet : 0 < A.det) (h : ScaledFormula A)
    (hcompare : KernelData A → CubeEstimate A)
    (hlower : ∀ {M : ℝ}, 1 ≤ M → (∀ i j, |A i j| ≤ M) →
      (((2 * Real.pi) * ((Fintype.card ι : ℝ) + 1) * M) ^ Fintype.card ι)⁻¹ ≤
        normal A / (2 * Real.pi) ^ Fintype.card ι) :
    Estimates A := by
  have hk := kernelData_of_scaled hdet h
  exact ⟨hk.positive, hk.main, hcompare hk, hlower⟩

end
end BlockLaws.Gaussian
