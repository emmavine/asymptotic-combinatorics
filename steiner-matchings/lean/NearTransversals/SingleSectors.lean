module

public import NearTransversals.BlockIntegral
public import NearTransversals.PeakNet

@[expose] public section

/-! One-block extraction, localization and sector statements for triple systems. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open MeasureTheory NearTransversals.Geometry

abbrev System (n : ℕ) := Finset (Finset (Fin n))

variable {n : ℕ}

def repeatPoint (z : Plane n) : Point n := fun p => z p.2

def Uniform (u : Point n) := ∀ i j x, u (i,x) = u (j,x)

def Cyclic (w : Array3 n) := ∀ i : Fin 3, wheel w i = w

def incidence (E : System n) : Array3 n := fun x y z =>
  if (x = y ∧ y = z) ∨ ({x,y,z} : Finset (Fin n)) ∈ E then 1 else 0

def linear (z : Plane n) := overlap (center n) (repeatPoint z) 0

def cubicForm (w : Array3 n) (z : Plane n) := form w (repeatPoint z)

def partialPower (w : Array3 n) (k : ℕ) (z : Plane n) :=
  cubicForm w z ^ k * linear z ^ (n-3*k)

def projected (α : ℝ) (u : Point n) (z : Plane n) :=
  low (perp u (repeatPoint z) 0) (parallelPart u (repeatPoint z) 0) ⌊α*n⌋₊

def rest (α : ℝ) (A : Finset (Point n)) (z : Plane n) :=
  blockTest z - projected α (center n) z - ∑ u ∈ A, projected α u z

def pair (G P : Plane n → ℂ) : ℂ :=
  (∫ z, original G P z) / ((Real.pi:ℂ)^n * n.factorial)

def contribution (w : Array3 n) (k : ℕ) (α : ℝ) (u : Point n) :=
  pair (partialPower w k) (projected α u)

def normalizedCount (E : System n) (k : ℕ) : ℝ :=
  matchingCount E k / steinerFactor n k

def main (n k : ℕ) : ℝ := Real.exp (2 * (k : ℝ) / n - 3 * (k : ℝ)^2 / (n:ℝ)^2)

def Data (E : System n) := Polystochastic (incidence E) ∧ Cyclic (incidence E) ∧ n-3*(n/3) ≤ 1

def Separation (p : Parameters) : Prop :=
  ∀ n ≥ p.start, ∀ E : System n, IsSteiner E →
    Data E ∧ ∃ A, RestrictedCover (incidence E) p.ε Uniform A

def Extraction (p : Parameters) : Prop :=
  ∀ n ≥ p.start, ∀ E : System n, IsSteiner E → ∀ k < n/3,
    ∀ A : Finset (Point n), RestrictedCover (incidence E) p.ε Uniform A →
    (normalizedCount E k:ℂ) = pair (partialPower (incidence E) k) (rest p.α A) +
      contribution (incidence E) k p.α (center n) + ∑ u ∈ A, contribution (incidence E) k p.α u

def Localization (p : Parameters) : Prop :=
  ∀ n ≥ p.start, ∀ E : System n, IsSteiner E → Data E → ∀ k < n/3,
    ∀ A : Finset (Point n), RestrictedCover (incidence E) p.ε Uniform A →
      ‖pair (partialPower (incidence E) k) (rest p.α A)‖ ≤ p.C/n

def Constant (p : Parameters) : Prop :=
  ∀ n ≥ p.start, ∀ E : System n, IsSteiner E → Data E → ∀ k < n/3,
    ‖contribution (incidence E) k p.α (center n) - (main n k:ℂ)‖ ≤ p.C/n

def Mixed (p : Parameters) : Prop :=
  ∀ n ≥ p.start, ∀ E : System n, IsSteiner E → Data E → ∀ k < n/3,
    ∀ u, Uniform u → ZeroMeans u → Peak (incidence E) p.ε u →
      ‖contribution (incidence E) k p.α u‖ ≤ p.C * refinedRate n (n-3*k) / n

end

end NearTransversals.OneBlock
