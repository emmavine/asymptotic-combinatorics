module

public import BlockLaws.Model.Scale
public import BlockLaws.Raw
public import BlockLaws.Gaussian.Statement

@[expose] public section

namespace BlockLaws.Transform

open Finset

variable {n D i j k : ℕ}

noncomputable section

open Gaussian Complex

variable {ι : Type} [Fintype ι]


/-- The characteristic function of the last word, with a real tilt. -/
def raw (r : Colour k → ℝ) (F : Fin n → Colour k → ι → ℝ) (w t : ι → ℝ) : ℂ :=
  ∏ z, ∑ c, (r c : ℂ) * Complex.exp
    (((w ⬝ᵥ F z c : ℝ) : ℂ) + ((t ⬝ᵥ F z c : ℝ) : ℂ) * Complex.I)

/-- The normalized integrand for fixed first colours. -/
def kernel (M : Matrix ι ι ℝ) (r : Colour k → ℝ)
    (F : Fin n → Colour k → ι → ℝ) (w t : ι → ℝ) : ℂ :=
  Complex.exp (-((q M w : ℝ) : ℂ) / 2 - ((t ⬝ᵥ M.mulVec w : ℝ) : ℂ) * Complex.I) *
    raw r F w t

def contrast (F : Fin n → Colour k → ι → ℝ) (t : ι → ℝ) (c : Fin k) : ℝ :=
  ∑ z, (1 - Real.cos (t ⬝ᵥ F z (some c) - t ⬝ᵥ F z none))

/-- Uniform suppression of the Fourier transform away from the principal region. -/
structure Damping : Prop where
  one : ∀ {n k : ℕ} {ι : Type} [Fintype ι] {r : Colour k → ℝ}
    {F : Fin n → Colour k → ι → ℝ} {w : ι → ℝ} {h : ℝ}, IsLaw r →
    1 ≤ h → (∀ c, 1 ≤ h * r c) → (∀ z c, |w ⬝ᵥ F z c| ≤ 1 / 8) →
    ∀ t c, ‖raw r F w t‖ ≤ ‖raw r F w 0‖ * Real.exp (-contrast F t c / (4 * h^2))
  all : ∀ {n k : ℕ} {ι : Type} [Fintype ι] {r : Colour k → ℝ}
    {F : Fin n → Colour k → ι → ℝ} {w t : ι → ℝ}, IsLaw r →
    centred r F → (∀ z c, |w ⬝ᵥ F z c| ≤ 1 / 8) →
    (∀ z c d, |t ⬝ᵥ F z c - t ⬝ᵥ F z d| ≤ 3) →
    ‖raw r F w t‖ ≤ ‖raw r F w 0‖ * Real.exp (-ss r F t / 64)

/-- The quadratic approximation keeps relative precision at large tilts. -/
def Expansion : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ {n k : ℕ} {ι : Type} [Fintype ι] {r : Colour k → ℝ}
    {F : Fin n → Colour k → ι → ℝ} {M : Matrix ι ι ℝ} {H e : ℝ},
    M.PosDef → IsLaw r → centred r F → 1 ≤ H → 0 ≤ e → K * e * H ^ 2 ≤ 1 →
    (∀ x, |ss r F x - q M x| ≤ e * q M x) →
    ∀ w t, q M w ≤ H ^ 2 → q M t ≤ H ^ 2 →
    (∀ z c, |w ⬝ᵥ F z c| ≤ e) → (∀ z c, |t ⬝ᵥ F z c| ≤ e) →
    ‖kernel M r F w t - (Real.exp (-q M t / 2) : ℂ)‖ ≤
      K * e * H ^ 2 * Real.exp (-q M t / 2)

end
end BlockLaws.Transform
