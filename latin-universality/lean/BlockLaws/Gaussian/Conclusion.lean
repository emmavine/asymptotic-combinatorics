module

public import BlockLaws.Gaussian.Comparison
public import BlockLaws.Gaussian.Inversion
public import BlockLaws.Gaussian.Lower

/-!
# Finite Gaussian approximation on the fundamental cube

The main identities are `integral_gaussian_eq`, `integral_character_zero` and
`integral_character_vanish`. The two error bounds `cube_error` and
`cube_error_relative` use the same local estimates. The latter also requires
an entrywise bound for the matrix.
-/

@[expose] public section

namespace BlockLaws.Gaussian
open Matrix MeasureTheory
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The full package of estimates for a positive definite matrix. -/
theorem estimates (hA : A.PosDef) : Estimates A :=
  estimates_of_scaled hA.det_pos (scaled_formula hA) cubeEstimate_of_kernelData
    (normal_lower hA)

/-- Converting the outer error to a multiple of the main term makes the full
relative loss explicit. -/
theorem cube_error_relative (hA : A.PosDef) {f : (ι → ℝ) → ℂ} (hf : Continuous f)
    {α β H : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hH : 0 ≤ H)
    (hc : {t | q A t ≤ H ^ 2} ⊆ cube ι)
    (hi : ∀ t, q A t ≤ H ^ 2 →
      ‖f t - (Real.exp (-q A t / 2) : ℂ)‖ ≤ α * Real.exp (-q A t / 2))
    (ho : ∀ t ∈ cube ι, H ^ 2 < q A t → ‖f t‖ ≤ β)
    {M : ℝ} (hM : 1 ≤ M) (hentry : ∀ i j, |A i j| ≤ M) :
    ‖(∫ t in cube ι, f t) - (normal A : ℂ)‖ ≤
      (α + (2 : ℝ) ^ Fintype.card ι * Real.exp (-(H ^ 2) / 4) +
        β * ((2 * Real.pi) * ((Fintype.card ι : ℝ) + 1) * M) ^ Fintype.card ι) * normal A := by
  have hM' := zero_lt_one.trans_le hM
  have hv := normal_lower hA hM hentry
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    mul_comm (normal A)] at hv
  apply (cube_error hA hf hα hβ hH hc hi ho).trans
  rw [add_mul _ (β * _) _, mul_assoc β]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hv hβ) _

end
end BlockLaws.Gaussian
