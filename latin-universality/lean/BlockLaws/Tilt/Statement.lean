module

public import BlockLaws.Covariance.Statement

/-!
# Tilting and Gaussian normalization in the original coordinates

The raw tilt has no margin component. Multiplication by the block matrix
maps it to the centered target. The Gaussian quotient uses the exact factor
for the fundamental cube in each dimension.
-/

@[expose] public section

namespace BlockLaws.Tilt
open Matrix
noncomputable section

/-- Gaussian mass divided by the volume of the Fourier cube. -/
def base {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : ℝ :=
  Gaussian.normal A / (2 * Real.pi) ^ Fintype.card ι

variable {n D i j k : ℕ}

/-- The linear solution, its quadratic cost and the Gaussian normalization. -/
structure Identities (A : Array3 n D) (l : Mark D)
    (s : Sizes i) (t : Sizes j) (u : Sizes k) (x : Block D i j k → ℤ) : Prop where
  solve : (joint n (V A s t u) (prob n u)).mulVec (rawTilt A l s t u x) =
    rawTarget n l s t u x
  raw_q : Gaussian.q (joint n (V A s t u) (prob n u)) (rawTilt A l s t u x) =
    radiusSq A l s t u x
  raw_dot : rawTilt A l s t u x ⬝ᵥ rawTarget n l s t u x = radiusSq A l s t u x
  radius_nonneg : 0 ≤ radiusSq A l s t u x
  quotient : Real.exp (-radiusSq A l s t u x / 2) *
      base (joint n (V A s t u) (prob n u)) / base ((n : ℝ) • marginCov (prob n u)) =
    reference A l s t u x

/-- A real tilt on the boundary of an ellipsoid, sufficient for a one-sided
tail estimate in the direction of the target. -/
def BoundaryTilt {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (y : ι → ℝ) (a : ℝ) : Prop :=
  ∃ v, Gaussian.q M v = a ^ 2 ∧ a ^ 2 ≤ v ⬝ᵥ y

end
end BlockLaws.Tilt
