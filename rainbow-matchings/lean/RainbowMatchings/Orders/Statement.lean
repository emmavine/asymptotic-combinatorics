module

public import RainbowMatchings.Coefficients

@[expose] public section

/-! A uniform expansion to every fixed order. The logarithm is formal. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The generating series of the signed packing sums through the matching size. -/
def packingSeries {n : ℕ} (s : Fin n) (χ : Coloring n) : PowerSeries ℝ :=
  PowerSeries.mk fun j => if j ≤ n/2 then b s χ j else 0

/-- Coefficients of the formal logarithm. -/
def logWeight {n : ℕ} (s : Fin n) (χ : Coloring n) (i : ℕ) : ℝ :=
  PowerSeries.coeff i (PowerSeries.logOf (packingSeries s χ))

/-- The multiplier series at a nonnegative integer argument. -/
def multiplierSeries (j : ℕ) : PowerSeries ℝ :=
  ∏ i ∈ range j, (1 - PowerSeries.X) *
    (1 - PowerSeries.C (2*(i:ℝ)+1) * PowerSeries.X)⁻¹ *
    (1 - PowerSeries.C ((i:ℝ)+1) * PowerSeries.X)⁻¹

/-- A single family of polynomials, simultaneous in the order and the argument. -/
def Multipliers (P : ℕ → Polynomial ℝ) : Prop :=
  ∀ r, (P r).natDegree ≤ 2*r ∧ ∀ j : ℕ,
    (P r).eval (j:ℝ) = PowerSeries.coeff r (multiplierSeries j)

/-- The Euler differential operator. -/
def euler (f : ℝ → ℝ) (u : ℝ) : ℝ := u * deriv f u

/-- Apply the polynomial in the Euler operator and evaluate at one. -/
def eulerValue (p : Polynomial ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ r ∈ range (p.natDegree+1), p.coeff r * (euler^[r]) f 1

/-- The exponential uses only logarithmic coefficients from 2 through 4h+2. -/
def profile (h : ℕ) (w : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (∑ i ∈ range (4*h+1), w (i+2) * u^(i+2))

def expansion (P : ℕ → Polynomial ℝ) (h n : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ r ∈ range (h+1), eulerValue (P r) (profile h w) / (n:ℝ)^r

/-- The constants may depend on h and are chosen before n and the factorization.
For i ≥ 2, natural division (i+1)/4 gives the ceiling of the real quotient (i-2)/4. -/
def AllOrders : Prop :=
  ∃ P : ℕ → Polynomial ℝ, Multipliers P ∧
  ∀ h : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n = 2*m →
    ∀ (s : Fin n) (χ : Coloring n), Factorization s χ →
      (∀ i : ℕ, 2 ≤ i → i ≤ 4*h+2 →
        |logWeight s χ i| ≤ C / (n:ℝ)^((i+1)/4)) ∧
      |ratio s χ m - expansion P h n (logWeight s χ)| ≤ C / (n:ℝ)^(h+1)

end

end RainbowMatchings
