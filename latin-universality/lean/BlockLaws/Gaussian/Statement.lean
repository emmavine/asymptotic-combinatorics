module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Gaussian integrals and Fourier inversion on a finite product of intervals

The integrals use ordinary Lebesgue measure. The factor normalizing Fourier inversion
is the reciprocal of the cube volume. All statements include the empty index type.
-/

@[expose] public section

namespace BlockLaws.Gaussian
open Matrix MeasureTheory
noncomputable section

/-- The fundamental cube for integer frequencies. -/
def cube (ι : Type) : Set (ι → ℝ) :=
  Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)

variable {ι : Type} [Fintype ι]

/-- The quadratic form in the exponent, in the original coordinates. -/
def q (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ A.mulVec x

/-- A zero frequency contributes the volume. A single nonzero integer coordinate
suffices for cancellation, even if the remaining coordinates are arbitrary reals. -/
structure CubeInversion (ι : Type) [Fintype ι] : Prop where
  constant : ∀ {v : ι → ℝ}, v = 0 →
    (∫ t in cube ι, Complex.exp (↑(t ⬝ᵥ v) * Complex.I)) =
      (((2 * Real.pi) ^ Fintype.card ι : ℝ) : ℂ)
  cancel : ∀ {v : ι → ℝ} (i : ι), v i ≠ 0 → (∃ z : ℤ, v i = (z : ℝ)) →
    (∫ t in cube ι, Complex.exp (↑(t ⬝ᵥ v) * Complex.I)) = 0

variable [DecidableEq ι]

/-- Total mass of the Gaussian kernel with precision matrix `A`. -/
def normal (A : Matrix ι ι ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi)) ^ Fintype.card ι / Real.sqrt A.det

/-- A relative estimate on an inner ellipsoid and a uniform bound on the rest of the
cube imply an absolute error estimate for the integral. -/
def CubeEstimate (A : Matrix ι ι ℝ) : Prop :=
  ∀ {f : (ι → ℝ) → ℂ}, Continuous f →
  ∀ {α β H : ℝ}, 0 ≤ α → 0 ≤ β → 0 ≤ H →
    {t | q A t ≤ H ^ 2} ⊆ cube ι →
    (∀ t, q A t ≤ H ^ 2 →
      ‖f t - (Real.exp (-q A t / 2) : ℂ)‖ ≤ α * Real.exp (-q A t / 2)) →
    (∀ t ∈ cube ι, H ^ 2 < q A t → ‖f t‖ ≤ β) →
    ‖(∫ t in cube ι, f t) - (normal A : ℂ)‖ ≤
      (α + (2 : ℝ) ^ Fintype.card ι * Real.exp (-(H ^ 2) / 4)) * normal A +
      β * (2 * Real.pi) ^ Fintype.card ι

/-- The finite-dimensional estimates for a positive definite matrix. -/
structure Estimates (A : Matrix ι ι ℝ) : Prop where
  positive : 0 < normal A
  integral : (∫ x, Real.exp (-q A x / 2)) = normal A
  approximation : CubeEstimate A
  lower : ∀ {M : ℝ}, 1 ≤ M → (∀ i j, |A i j| ≤ M) →
    (((2 * Real.pi) * ((Fintype.card ι : ℝ) + 1) * M) ^ Fintype.card ι)⁻¹ ≤
      normal A / (2 * Real.pi) ^ Fintype.card ι

end
end BlockLaws.Gaussian
