module

public import NearTransversals.Statement

@[expose] public section

/-!
# The three blocks of variables in the weighted problem

All coordinates in this file are Euclidean. In particular a unit constant
vector has coordinates 1 / √n. The Gaussian pairing is defined directly,
so its evaluation on the square-free test is a separate proof obligation.
-/

namespace NearTransversals

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable section

abbrev Coord (n : ℕ) := Fin 3 × Fin n
abbrev Point (n : ℕ) := Coord n → ℂ

variable {n : ℕ}

def UnitBlocks (u : Point n) : Prop :=
  ∀ i : Fin 3, ∑ x : Fin n, ‖u (i, x)‖ ^ 2 = 1

def center (n : ℕ) : Point n := fun _ => 1 / (Real.sqrt n : ℂ)

def overlap (u z : Point n) (i : Fin 3) : ℂ :=
  ∑ x : Fin n, conj (u (i, x)) * z (i, x)

def form (w : Array3 n) (z : Point n) : ℂ :=
  (∑ x, ∑ y, ∑ t, (w x y t : ℂ) * z (0,x) * z (1,y) * z (2,t)) / (Real.sqrt n : ℂ)

def freeForm (z : Point n) : ℂ := ∏ i : Fin 3, overlap (center n) z i

def replaceBlock (u : Point n) (i : Fin 3) (v : Fin n → ℂ) : Point n :=
  fun p => if p.1 = i then v p.2 else u p

/-- The three equations obtained by varying the blocks one at a time. -/
def Stationary (w : Array3 n) (u : Point n) (lam : ℝ) : Prop :=
  UnitBlocks u ∧ 0 < lam ∧ lam ≤ 1 ∧
  ∀ (i : Fin 3) (x : Fin n), form w (replaceBlock u i (Pi.single x 1)) =
    (lam : ℂ) * conj (u (i,x))

def ZeroMeans (u : Point n) : Prop := ∀ i : Fin 3, ∑ x : Fin n, u (i,x) = 0

/-- One representative per relevant nonconstant direction. The constant
direction is always added separately. The last condition states that the caps cover
all points close to attaining the maximum. -/
structure Cover (w : Array3 n) (ε : ℝ) (A : Finset (Point n)) : Prop where
  size : A.card ≤ 2 * n
  good : ∀ u ∈ A, ZeroMeans u ∧ ∃ lam : ℝ, 1 - ε ≤ lam ∧ Stationary w u lam
  separate : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∀ i : Fin 3, ‖overlap u v i‖ ≤ 12 * ε
  covers : ∀ z : Point n, UnitBlocks z → 1 - ε ≤ ‖form w z‖ →
    ∃ u, (u = center n ∨ u ∈ A) ∧
      ∀ i : Fin 3, 1 - ‖overlap u z i‖ ^ 2 ≤ 256 * ε

def test (z : Point n) : ℂ :=
  ∏ i : Fin 3, ∏ x : Fin n, (Real.sqrt n : ℂ) * z (i,x)

def parallelPart (u z : Point n) (i : Fin 3) (x : Fin n) : ℂ :=
  u (i,x) * overlap u z i

/-- Select at most ⌊αn⌋ perpendicular positions independently in each block. -/
def sector (α : ℝ) (u z : Point n) : ℂ :=
  ∏ i : Fin 3, ∑ S ∈ (univ : Finset (Fin n)).powerset with S.card ≤ ⌊α * n⌋₊,
    ∏ x : Fin n, (Real.sqrt n : ℂ) *
      (if x ∈ S then z (i,x) - parallelPart u z i x else parallelPart u z i x)

def residual (α : ℝ) (A : Finset (Point n)) (z : Point n) : ℂ :=
  test z - sector α (center n) z - ∑ u ∈ A, sector α u z

def pairing (G P : Point n → ℂ) : ℂ :=
  (∫ z : Point n, G z * conj (P z) *
    Complex.exp (-(∑ c, z c * conj (z c)))) /
    ((Real.pi : ℂ) ^ (Fintype.card (Coord n)) * (n.factorial : ℂ) ^ 3)

def partialForm (w : Array3 n) (k : ℕ) (z : Point n) : ℂ :=
  form w z ^ k * freeForm z ^ (n - k)

def part (w : Array3 n) (k : ℕ) (α : ℝ) (u : Point n) : ℂ :=
  pairing (partialForm w k) (sector α u)

def normalized (w : Array3 n) (k : ℕ) : ℝ := permanent w k / latinFactor n k

def leading (w : Array3 n) (k : ℕ) : ℝ :=
  Real.exp (-(kappa w * (k : ℝ) ^ 2) / (2 * (n : ℝ) ^ 2))

/-- The parameters are chosen before the data. -/
structure Parameters where
  α : ℝ
  ε : ℝ
  C : ℝ
  start : ℕ
  alpha_pos : 0 < α
  alpha_small : α ≤ 1/100
  epsilon_pos : 0 < ε
  epsilon_small : ε ≤ α / 10^8
  pos : 0 < C
  first : 1 ≤ start

/-- Existence of a separated cover by stationary points. -/
def Separation (p : Parameters) : Prop :=
  ∀ n ≥ p.start, ∀ w : Array3 n, Polystochastic w →
    ∃ A : Finset (Point n), Cover w p.ε A

/-- Extraction and linearity, with both errors and all phases retained. -/
def Extraction (sizes : ℕ → ℕ → Prop) (p : Parameters) : Prop :=
  ∀ n ≥ p.start, ∀ w : Array3 n, Polystochastic w → ∀ k < n, sizes n k →
    ∀ A : Finset (Point n), Cover w p.ε A →
    (normalized w k : ℂ) = pairing (partialForm w k) (residual p.α A) +
      part w k p.α (center n) + ∑ u ∈ A, part w k p.α u

/-- Bound for the residual after cap estimates and extraction of the marking variable. -/
def Localization (sizes : ℕ → ℕ → Prop) (p : Parameters) : Prop :=
  ∀ n ≥ p.start, ∀ w : Array3 n, Polystochastic w → ∀ k < n, sizes n k →
    ∀ A : Finset (Point n), Cover w p.ε A →
    ‖pairing (partialForm w k) (residual p.α A)‖ ≤ p.C / n

/-- The contribution at the constant direction. -/
def ConstantSector (sizes : ℕ → ℕ → Prop) (p : Parameters) : Prop :=
  ∀ n ≥ p.start, ∀ w : Array3 n, Polystochastic w → ∀ k < n, sizes n k →
    ‖part w k p.α (center n) - (leading w k : ℂ)‖ ≤ p.C / n

/-- One nonconstant sector, including the case of vanishing amplitudes. -/
def MixedSector (sizes : ℕ → ℕ → Prop) (p : Parameters) : Prop :=
  ∀ n ≥ p.start, ∀ w : Array3 n, Polystochastic w → ∀ k < n, sizes n k →
    ∀ u : Point n, ZeroMeans u → ∀ lam : ℝ, 1 - p.ε ≤ lam → Stationary w u lam →
    ‖part w k p.α u‖ ≤ p.C / ((n : ℝ) * Real.sqrt n)

end

end NearTransversals
