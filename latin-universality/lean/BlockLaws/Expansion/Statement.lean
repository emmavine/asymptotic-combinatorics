module

public import BlockLaws.Transform.Statement

/-!
# A uniform relative expansion of the tilted transform

The quadratic term of each factor is removed before multiplying the
errors. This preserves relative accuracy even when the target Gaussian
is very small.
-/

@[expose] public section

namespace BlockLaws.Expansion
open Finset Matrix
noncomputable section

/-- The finite estimate at one specified constant. -/
def ExpansionAt (K : ℝ) : Prop :=
  ∀ {n k : ℕ} {ι : Type} [Fintype ι] {r : Colour k → ℝ}
    {F : Fin n → Colour k → ι → ℝ} {M : Matrix ι ι ℝ} {H e : ℝ},
    M.PosDef → IsLaw r → centred r F → 1 ≤ H → 0 ≤ e → K * e * H ^ 2 ≤ 1 →
    (∀ x, |ss r F x - Gaussian.q M x| ≤ e * Gaussian.q M x) →
    ∀ w t, Gaussian.q M w ≤ H ^ 2 → Gaussian.q M t ≤ H ^ 2 →
    (∀ z c, |w ⬝ᵥ F z c| ≤ e) → (∀ z c, |t ⬝ᵥ F z c| ≤ e) →
    ‖Transform.kernel M r F w t - (Real.exp (-Gaussian.q M t / 2) : ℂ)‖ ≤
      K * e * H ^ 2 * Real.exp (-Gaussian.q M t / 2)

variable {α : Type} [Fintype α]

/-- A complex-valued expectation with real weights. -/
def cavg (r : α → ℝ) (g : α → ℂ) : ℂ := ∑ a, (r a : ℂ) * g a

/-- The positive second moment that controls the remainder. -/
def moment (r : α → ℝ) (g : α → ℂ) : ℝ := avg r (fun a => ‖g a‖ ^ 2)

/-- The quadratic term in the complex exponential expansion. -/
def quadratic (r : α → ℝ) (g : α → ℂ) : ℂ := cavg r (fun a => g a ^ 2) / 2

/-- A centered exponential factor after removal of its quadratic term. -/
def corrected (r : α → ℝ) (g : α → ℂ) : ℂ :=
  Complex.exp (-quadratic r g) * cavg r (fun a => Complex.exp (g a))

variable {n k : ℕ} {ι : Type} [Fintype ι]

/-- The real tilt and the imaginary Fourier phase at one letter. -/
def packet (F : Fin n → Colour k → ι → ℝ) (w t : ι → ℝ) (z : Fin n) (c : Colour k) : ℂ :=
  ((w ⬝ᵥ F z c : ℝ) : ℂ) + ((t ⬝ᵥ F z c : ℝ) : ℂ) * Complex.I

/-- The signed error in the combined quadratic exponent, before exponentiation. -/
def residual (M : Matrix ι ι ℝ) (r : Colour k → ℝ)
    (F : Fin n → Colour k → ι → ℝ) (w t : ι → ℝ) : ℂ :=
  (∑ z, quadratic r (packet F w t z)) -
    ((((Gaussian.q M w - Gaussian.q M t : ℝ) : ℂ) / 2) +
      ((t ⬝ᵥ M.mulVec w : ℝ) : ℂ) * Complex.I)

end
end BlockLaws.Expansion
