module

public import Mathlib

@[expose] public section

/-!
# Definitions and statements of the independent parts

Three propositions are stated here and proved in other modules: `PartialSums` in `PartialSums/Lemma`, `Comparison` in `Compare/Main` and
`ApproximateTransfer` in `Transfer/Approximate`. None of them mentions Latin squares.
-/

namespace Duplex
open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-! ## Sums of few disjoint entries -/

/-- `near` is the neighbour relation of the grid, `box` the partition into boxes. Less than `N` entries can have a list of
at most `w` forbidden letters for which no sum of at most `r + 1` letter-disjoint entries, off the list, is near. -/
def PartialSums : Prop :=
  ∀ (I V G : Type) [Fintype I] [Fintype V] [AddCommGroup G] (letters : I → Finset V) (b : I → G)
    (near : Set G) (M₀ L₀ D₀ N q w : ℕ) (box : G → Fin M₀),
    (∀ i, (letters i).Nonempty ∧ #(letters i) ≤ 3) → (∀ g ∈ near, -g ∈ near) → (∀ g h, box g = box h → g - h ∈ near) →
    (∀ g, #{i | b i - g ∈ near} ≤ L₀) → (∀ v, #{i | v ∈ letters i} ≤ D₀) → 2 ≤ q → 0 < N →
    ((M₀ * L₀ : ℕ) : ℝ) / (q * N) + ((M₀ * L₀ * D₀ : ℕ) : ℝ) / N ^ 2 *
      ((3 * (q - 1) + 1) * w + 3 * ((3 * (q - 1) + 1).choose 2 : ℕ)) < 1 →
    #{i | ∃ W : Finset V, #W ≤ w ∧ ∀ J : Finset I, J.Nonempty → #J ≤ 3 * (q - 1) + 1 →
      (∀ j ∈ J, Disjoint (letters j) W) → (J : Set I).PairwiseDisjoint letters →
      (∑ j ∈ J, b j) - b i ∉ near} < N

/-! ## Sums over pairings, with one formal variable -/

section Pairs
variable {σ A : Type} [Fintype σ] [CommRing A]

/-- The second order operator with coefficients `M`. -/
def laplace (M : Matrix σ σ A) (f : MvPolynomial σ A) : MvPolynomial σ A :=
  ∑ v, ∑ w, MvPolynomial.C (M v w) * MvPolynomial.pderiv v (MvPolynomial.pderiv w f)

/-- Sum over the pairings of all occurrences: the value at zero of `exp (laplace M / 2) f`. -/
def pairings [Algebra ℚ A] (M : Matrix σ σ A) (f : MvPolynomial σ A) : A :=
  ∑ h ∈ range (f.totalDegree + 1),
    algebraMap ℚ A (1 / (2 ^ h * h.factorial : ℕ)) * MvPolynomial.eval 0 ((laplace M)^[h] f)

/-- The truncated exponential of minus half the sum of squares. -/
def damp [Algebra ℚ A] (N : ℕ) : MvPolynomial σ A :=
  ∑ k ∈ range (N + 1), MvPolynomial.C (algebraMap ℚ A (1 / (2 ^ k * k.factorial : ℕ))) *
    (-∑ v, MvPolynomial.X v ^ 2) ^ k

/-- `B t - B² t² + B³ t³ - …` -/
def resolvent (B : Matrix σ σ A) : Matrix σ σ (PowerSeries A) :=
  Matrix.of fun v w => PowerSeries.mk fun q => if q = 0 then 0 else (-1) ^ (q - 1) * (B ^ q) v w

end Pairs

/-! ## Weighted diagonals -/

abbrev Triple (m : ℕ) := Fin 3 → Fin m
abbrev Vect (m : ℕ) := Fin 3 → Fin m → ℂ

variable {m : ℕ}

/-- Density of the joint law of the coordinates `i` and `j`. -/
def pair (μ : Triple m → ℝ) (i j : Fin 3) (a b : Fin m) : ℝ :=
  (m : ℝ) ^ 2 * ∑ e : Triple m with e i = a ∧ e j = b, μ e

def cubic (μ : Triple m → ℝ) (u : Vect m) : ℂ := ∑ e, (μ e : ℂ) * ∏ i, u i (e i)

def Unit (u : Vect m) : Prop := ∀ i, ∑ a, ‖u i a‖ ^ 2 = m

/-- Sum over the sets of `m` disjoint triples of the product of the weights. -/
def diagonals (μ : Triple m → ℝ) : ℝ :=
  ∑ s : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), ∏ a, μ ![a, s.1 a, s.2 a]

def energy (μ : Triple m → ℝ) : ℝ := (m : ℝ) ^ 2 * ∑ e, μ e ^ 2

/-- Uniform marginals, pair densities at most `J`, mean square distance to one at most `0.51`, spectral gap, cubic norm. -/
structure Regular (g J : ℝ) (μ : Triple m → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ μ e
  uniform : ∀ i a, ∑ e : Triple m with e i = a, μ e = 1 / m
  bounded : ∀ i j, i ≠ j → ∀ a b, pair μ i j a b ≤ J
  close : ∀ i j, i ≠ j → ∑ a, ∑ b, (pair μ i j a b - 1) ^ 2 ≤ 0.51 ^ 2 * (m : ℝ) ^ 2
  gap : ∀ y : Fin 3 → Fin m → ℝ,
    |∑ i, ∑ j ∈ univ.erase i, ∑ a, ∑ b, (pair μ i j a b - 1) / m * (y i a * y j b)| ≤
      (1 - g) * ∑ i, ∑ a, y i a ^ 2
  norm : ∀ u, Unit u → ‖cubic μ u‖ ≤ 5 / 2

/-- Separated families of phases of small energy have at most `m ^ 3` members. -/
def FewPhases (c θ : ℝ) (μ : Triple m → ℝ) : Prop :=
  ∀ (P : Finset (Vect m)), (∀ φ ∈ P, (∀ i a, ‖φ i a‖ = 1) ∧
      ∑ e, μ e * ‖1 - ∏ i, φ i (e i)‖ ^ 2 ≤ θ) →
    (∀ φ ∈ P, ∀ ψ ∈ P, φ ≠ ψ → ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ = 1) →
      ∃ i, c * m ≤ ∑ a, ‖φ i a - z i * ψ i a‖ ^ 2) → #P ≤ m ^ 3

def Stationary (μ : Triple m → ℝ) (u : Vect m) (lam : ℝ) : Prop :=
  Unit u ∧ 0 < lam ∧ ∀ i a, (m : ℂ) * ∑ e : Triple m with e i = a, (μ e : ℂ) * ∏ j ∈ univ.erase i, u j (e j) =
    lam * conj (u i a)

/-- The stationary points which count: amplitudes near one and value at least `1 - 30 log m / m`. -/
def Peak (t : ℝ) (μ : Triple m → ℝ) (u : Vect m) (lam : ℝ) : Prop :=
  Stationary μ u lam ∧ m * (1 - lam) ≤ 30 * Real.log m ∧
    ∀ i, (1 - t ^ 2) * (m : ℝ) ^ 2 ≤ (∑ a, ‖u i a‖) ^ 2

/-- No cancellation between the peaks. -/
def Coherent (t δ : ℝ) (μ : Triple m → ℝ) : Prop :=
  ∀ u lam, Peak t μ u lam → ‖(∏ i, ∏ a, conj (u i a)) - 1‖ ≤ δ ∧ (∀ i a, |‖u i a‖ - 1| ≤ δ) ∧
    ∀ e, μ e ≠ 0 → ‖(∏ i, u i (e i)) - 1‖ ≤ δ

/-- **Comparison of two laws.** Two laws with the same pair densities and the same peaks have comparable sums over diagonals.
The common factor of both laws does not appear. The order of the constants is the one of the proof. -/
def Comparison : Prop :=
  ∀ g : ℝ, 0 < g → ∃ N₀ : ℕ, ∃ t c : ℝ, 0 < N₀ ∧ 0 < t ∧ t ≤ g / 100 ∧ 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ,
    ∀ m ≥ m₀, ∀ (J θ : ℝ), 1 ≤ J → J ^ N₀ ≤ m → 1 ≤ θ ^ N₀ * m → 0 < θ → ∀ μ ν : Triple m → ℝ,
      (∀ ξ ∈ ({μ, ν} : Set (Triple m → ℝ)), Regular g J ξ ∧ FewPhases c θ ξ ∧ Coherent t δ ξ) →
      (∀ i j, i ≠ j → pair μ i j = pair ν i j) → (∀ u lam, Peak t μ u lam ↔ Peak t ν u lam) →
      0 < diagonals μ ∧
        |diagonals ν - Real.exp ((energy μ - energy ν) / 2) * diagonals μ| ≤ ε * diagonals μ

/-! ## Simultaneous congruences with an approximate test -/

/-- The short tests only have to be within `1/8` of an integer. -/
def ApproximateTransfer : Prop :=
  ∀ (ι E V : Type) [Fintype ι] [Fintype E] (A : E → Finset V) (D : Finset E) (δ : ι → E → ℝ)
    (K U : ℝ) (M l : ℕ) (u : ι → ℝ), 0 < K → 1 ≤ U → 4 * Fintype.card ι * U ≤ M → 0 < M →
    M ^ Fintype.card ι < 2 ^ l →
    (∀ a : ι → ℤ, (∀ i, |(a i : ℝ)| ≤ U) → ∀ b : V → ℝ,
      ∑ e ∈ D, |(∑ i, a i * δ i e) - ∑ v ∈ A e, b v| < K → ∃ z : ℤ, |(∑ i, a i * u i) - z| ≤ 1 / 8) →
    ∃ w : E → ℝ, (∀ e ∉ D, w e = 0) ∧ (∀ v, ∑ e with v ∈ A e, w e = 0) ∧
      (∀ e, |w e| ≤ 4 * (l : ℝ) ^ 2 / K) ∧
      ∀ i, ∃ z : ℤ, |(∑ e, w e * δ i e) - u i - z| ≤ (8 * (l : ℝ) ^ 2 + 1) / U

end

end Duplex
