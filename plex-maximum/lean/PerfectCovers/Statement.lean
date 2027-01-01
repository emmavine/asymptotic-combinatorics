module

public import NearTransversals.SingleSectors
public import NearTransversals.ScaledStationary

@[expose] public section

/-! Perfect matchings, prescribed holes, and the sum over stationary classes. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Geometry

variable {n : ℕ}

def latinTop (n : ℕ) : ℝ := (n : ℝ) * Real.exp (-(1:ℝ)/2) * latinFactor n n

def steinerTop (n : ℕ) : ℝ := (n : ℝ) * Real.exp ((1:ℝ)/3) * steinerFactor n (n/3)

def UpperBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    (∀ L : Square n, IsLatin L → (count L n : ℝ) ≤ (1+C/Real.sqrt n)*latinTop n) ∧
    (3 ∣ n → ∀ E : OneBlock.System n, IsSteiner E →
      (matchingCount E (n/3) : ℝ) ≤ (1+C/Real.sqrt n)*steinerTop n)

def LatinSharp : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Odd n ∨ 4 ∣ n →
    ∃ L : Square n, IsLatin L ∧ |(count L n : ℝ) - latinTop n| ≤ δ * latinTop n

/-- A line consists of three distinct labels adding to zero. -/
def lines {G : Type*} [AddCommGroup G] (f : Fin n → G) : OneBlock.System n :=
  (univ.powersetCard 3).filter fun t => ∑ x ∈ t, f x = 0

def GeometrySharp {G : Type*} [AddCommGroup G] (f : Fin n → G) (δ : ℝ) : Prop :=
  3 ∣ n ∧ IsSteiner (lines f) ∧
    |(matchingCount (lines f) (n/3) : ℝ) - steinerTop n| ≤ δ * steinerTop n

/-- The bijections in the conclusion also assert the sizes of the two point sets. -/
def SteinerSharp : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ D : ℕ, 1 ≤ D ∧ ∀ d ≥ D,
    (∃ f : Fin (3^d) ≃ (Fin d → ZMod 3), GeometrySharp f δ) ∧
    (∃ f : Fin (2^(2*d)-1) ≃ {x : Fin (2*d) → ZMod 2 // x ≠ 0},
      GeometrySharp (fun i => (f i).val) δ)

def avoids (L : Square n) (D : Fin 3 → Finset (Fin n)) (S : Finset (Cell n)) : Prop :=
  ∀ c ∈ S, c.1 ∉ D 0 ∧ c.2 ∉ D 1 ∧ L c.1 c.2 ∉ D 2

def latinHoles (L : Square n) (D : Fin 3 → Finset (Fin n)) (k : ℕ) : ℕ :=
  ((transversals L k).filter (avoids L D)).card

def steinerHoles (E : OneBlock.System n) (D : Finset (Fin n)) (k : ℕ) : ℕ :=
  matchingCount (E.filter fun t => Disjoint t D) k

def through (L : Square n) (c e : Cell n) : ℕ :=
  ((transversals L n).filter fun S => c ∈ S ∧ e ∈ S).card

/-- The numbers of missing points may vary with the order, below a fixed bound. -/
def HoleBounds : Prop :=
  ∀ b : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, b+1 ≤ N ∧ ∀ n ≥ N, ∀ d ≤ b,
    (∀ L : Square n, IsLatin L → ∀ D : Fin 3 → Finset (Fin n), (∀ i, (D i).card = d) →
      (latinHoles L D (n-d) : ℝ) ≤ C*n*((n-d).factorial : ℝ)^2 / (n:ℝ)^(n-d)) ∧
    (∀ E : OneBlock.System n, IsSteiner E → ∀ D : Finset (Fin n), D.card = d →
      ∀ k : ℕ, 3*k = n-d →
      (steinerHoles E D k : ℝ) ≤ C*n*((n-d).factorial : ℝ) /
        ((k.factorial : ℝ) * (6*(n:ℝ))^k))

def TwoCells : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n, IsLatin L →
    ∀ c e : Cell n, c ≠ e → Compatible L {c,e} →
      (through L c e : ℝ) ≤ C / (n:ℝ)^2 * n * latinFactor n n

/-- Product-one phases, with one phase for each of the three blocks. -/
def Equivalent (u v : Point n) : Prop :=
  ∃ a : Fin 3 → ℂ, (∀ i, ‖a i‖ = 1) ∧ (∏ i, a i) = 1 ∧
    ∀ i x, v (i,x) = a i * u (i,x)

/-- All stationary classes, including the constant one, exactly once.
For a single block the predicate restricts to three equal vectors. -/
structure Representatives (w : Array3 n) (ε : ℝ) (P : Point n → Prop)
    (A : Finset (Point n)) : Prop where
  good : ∀ u ∈ A, Peak w ε u ∧ P u
  distinct : ∀ u ∈ A, ∀ v ∈ A, Equivalent u v → u = v
  complete : ∀ u, Peak w ε u → P u → ∃ v ∈ A, Equivalent v u

def AllBlocks (_ : Point n) := True

/-- Coordinates are Euclidean. The test restores mean-square-one normalization. -/
def Z (u : Point n) : ℂ := conj (test u)

def stationarySum (w : Array3 n) (A : Finset (Point n)) : ℂ :=
  ∑ u ∈ A, (‖form w u‖ : ℂ)^n * Z u

/-- A single threshold works for all squares and all choices of representatives.
The error bound is additive, including in the case of cancellation. -/
def FullFormula : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n, IsLatin L →
      (∃ A, Representatives (graph L) ε AllBlocks A) ∧
      ∀ A, Representatives (graph L) ε AllBlocks A →
        ‖((count L n : ℝ) / latinFactor n n : ℝ) - (Real.exp (-(1:ℝ)/2) : ℂ) *
          stationarySum (graph L) A‖ ≤ δ*n

def SeparationFacts (w : Array3 n) (ε : ℝ) (P : Point n → Prop) : Prop :=
  (∃ A, Representatives w ε P A) ∧
  (∀ A, Representatives w ε P A → (A.card : ℝ) ≤ (1+16*ε)*n) ∧
  (∀ u, Peak w ε u → P u → ∀ v, Peak w ε v → P v → ¬ Equivalent u v → Apart ε u v) ∧
  (∀ u, Peak w ε u → P u →
    (¬ Equivalent (center n) u → ZeroMeans u) ∧
    (∀ p, ‖scaled u p‖ ≤ 1 / ‖form w u‖) ∧
    (∀ i, ∑ x, |‖scaled u (i,x)‖^2-1| ≤ 8*n*(1-‖form w u‖))) ∧
  (∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ε → ∀ z, P z → High w ξ z →
    ∃ u, P u ∧ Peak w ε u ∧ ∀ i, distance u z i ≤ 10*Real.sqrt ξ)

def FineSeparation : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ, 0 < n →
    (∀ w : Array3 n, Polystochastic w → SeparationFacts w ε AllBlocks) ∧
    (∀ w : Array3 n, Polystochastic w → OneBlock.Cyclic w →
      SeparationFacts w ε OneBlock.Uniform)

end

end PerfectCovers
