module

public import Mathlib

@[expose] public section

/-!
# The maximum permanent of a polystochastic array

The definitions are followed by eleven exercises. They state the four
theorems in Section 1 and the positive diagonal assertion of Corollary 1.5.
Every order threshold may depend on the fixed dimension.
-/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

abbrev Cell (d n : ℕ) := Fin d → Fin n
abbrev Weights (d n : ℕ) := Cell d n → ℝ

variable {d n : ℕ}

/-- Nonnegative entries and sum one on each axial line. -/
structure Polystochastic (w : Weights d n) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  line : ∀ (i : Fin d) (x : Cell d n), ∑ a, w (Function.update x i a) = 1

/-- Each part sees as many letters as there are cells. -/
def Diagonal (S : Finset (Cell d n)) : Prop :=
  ∀ i, (S.image fun x => x i).card = S.card

def diagonals (d n k : ℕ) : Finset (Finset (Cell d n)) :=
  (univ.powersetCard k).filter Diagonal

/-- Diagonals are unordered. A diagonal of weight zero contributes zero. -/
def permanent (w : Weights d n) (k : ℕ) : ℝ :=
  ∑ S ∈ diagonals d n k, ∏ x ∈ S, w x

def density (w : Weights d n) : ℝ :=
  (∑ x, w x ^ 2) / (n:ℝ)^(d-1)

def normalized (w : Weights d n) (k : ℕ) : ℝ :=
  permanent w k * (k.factorial : ℝ) * (n:ℝ)^k / (n.descFactorial k : ℝ)^d

def scale (d n : ℕ) : ℝ :=
  n * (n.factorial : ℝ)^(d-1) / (n:ℝ)^n

def value (w : Weights d n) : ℝ := permanent w n / scale d n

/-- In dimension three the leading factor depends on the second moment. -/
def PartialThree : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights 3 n,
    Polystochastic w → ∀ k < n,
      |normalized w k - Real.exp (-(density w * (k:ℝ)^2) / (2 * (n:ℝ)^2))|
        ≤ C / Real.sqrt n

/-- Uniform in the length up to n-1. The error is O(n^(1-d/2)). -/
def PartialHigher (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n,
    Polystochastic w → ∀ k < n, |normalized w k - 1| ≤ C / Real.sqrt ((n:ℝ)^(d-2))

def correction (w : Weights d n) (k : ℕ) : ℝ :=
  (-1:ℝ)^d * density w * (k.descFactorial 2 : ℝ) / (2 * (n:ℝ)^(d-1))

/-- Uniform for at least two unused letters in each part. -/
def PartialCorrection (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n,
    Polystochastic w → ∀ k, k + 2 ≤ n →
      |normalized w k - 1 - correction w k| ≤ C / (n:ℝ)^(d-2)

def NearDiagonal (d : ℕ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n, Polystochastic w →
    ∃ S ∈ diagonals d n (n-1), ∀ x ∈ S, 0 < w x

def exceptional (d n : ℕ) : Prop := Odd d ∧ n % 4 = 2

def target (d n : ℕ) : ℝ :=
  if exceptional d n then
    if d = 3 then Real.exp (-(1:ℝ)/4) / 2 else 1/2
  else if d = 3 then Real.exp (-(1:ℝ)/2) else 1

def IsMaximizer (w : Weights d n) : Prop :=
  Polystochastic w ∧ ∀ v : Weights d n, Polystochastic v → value v ≤ value w

def Integral (w : Weights d n) : Prop := ∀ x, w x = 0 ∨ w x = 1

def MaximumLimit (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∃ w : Weights d n, IsMaximizer w ∧ |value w - target d n| ≤ ε

/-- All maximizers have this form at sufficiently large nonexceptional orders. -/
def IsAdditive (w : Weights d n) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (a : Fin d → (Fin n ≃ A)),
    d • (∑ y : A, y) = 0 ∧
    ∀ x, w x = if (∑ i, a i (x i)) = 0 then 1 else 0

def ExactReduction (d : ℕ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ¬ exceptional d n → ∀ w : Weights d n,
    IsMaximizer w → IsAdditive w

/-- Fibres of size two in each coordinate. Their common target group is finite
since each map is surjective from a finite type. -/
def DoubleFibres {A : Type} (a : Fin d → Fin n → A) : Prop :=
  ∀ i y, (univ.filter fun x => a i x = y).card = 2

def half {A : Type} [AddCommGroup A] (a : Fin d → Fin n → A) : Weights d n :=
  fun x => if (∑ i, a i (x i)) = 0 then 1/2 else 0

def HalfConstruction (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, exceptional d n →
    (∃ (A : Type) (_ : AddCommGroup A) (a : Fin d → Fin n → A), DoubleFibres a) ∧
    ∀ (A : Type) [AddCommGroup A] (a : Fin d → Fin n → A), DoubleFibres a →
      Polystochastic (half a) ∧ |value (half a) - target d n| ≤ ε

/-- Both bounds refer to the same group and the same three maps. -/
def CloseToHalf (w : Weights 3 n) (ε : ℝ) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (a : Fin 3 → Fin n → A), DoubleFibres a ∧
    (∑ x, if (∑ i, a i (x i)) = 0 then 0 else w x) ≤ ε * n ∧
    (∑ x, if (∑ i, a i (x i)) = 0 then (w x - 1/2)^2 else 0) ≤ ε * (n:ℝ)^2

/-- Two uniform implications, equivalent to the criterion along sequences. -/
def HalfStability : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ n ≥ N, n % 4 = 2 → ∀ w : Weights 3 n, Polystochastic w →
      (|value w - Real.exp (-(1:ℝ)/4)/2| ≤ δ → CloseToHalf w ε) ∧
      (CloseToHalf w δ → |value w - Real.exp (-(1:ℝ)/4)/2| ≤ ε)

/-- The ratio of the maximum over the whole polytope to the maximum
over zero-one arrays, with strict separation for all large orders in this class. -/
def IntegralityGap : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, n % 4 = 2 →
    ∃ w v : Weights 3 n, IsMaximizer w ∧ Polystochastic v ∧ Integral v ∧
      (∀ u : Weights 3 n, Polystochastic u → Integral u → value u ≤ value v) ∧
      0 < value v ∧ value v < value w ∧
      |value w / value v - Real.exp (1/4)| ≤ ε

/-- Theorem 1.1. The unrestricted maximum divided by the positive integral maximum. -/
theorem integrality_gap : IntegralityGap := by
  sorry

/-- Theorem 1.1. Every double-fibre construction beats every integral array.
The ratio to the integral maximum has the same limit, uniformly in the labels. -/
theorem explicit_gap (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, n % 4 = 2 →
    (∃ (A : Type) (_ : AddCommGroup A) (a : Fin 3 → Fin n → A), DoubleFibres a) ∧
    ∃ v : Weights 3 n, Polystochastic v ∧ Integral v ∧
      (∀ u : Weights 3 n, Polystochastic u → Integral u → value u ≤ value v) ∧
      0 < value v ∧
      ∀ (A : Type) [AddCommGroup A] (a : Fin 3 → Fin n → A), DoubleFibres a →
        Polystochastic (half a) ∧ value v < value (half a) ∧
        |value (half a) / value v - Real.exp (1/4)| ≤ ε := by
  sorry

/-- Theorem 1.2. Both implications use the same maps for both error bounds. -/
theorem stability_three : HalfStability := by
  sorry

/-- Theorem 1.3. The four leading terms, including existence of a maximizer. -/
theorem maximum_limit (hd : 3 ≤ d) : MaximumLimit d := by
  sorry

/-- Theorems 1.1 and 1.3. All double-fibre constructions at exceptional orders. -/
theorem half_construction (hd : 3 ≤ d) : HalfConstruction d := by
  sorry

/-- Theorem 1.3. Every maximizer is admissible and additive outside the exceptional range. -/
theorem exact_reduction (hd : 3 ≤ d) : ExactReduction d := by
  sorry

/-- Theorem 1.3. An integral array attains the unrestricted maximum there. -/
theorem integral_maximum (hd : 3 ≤ d) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ¬ exceptional d n →
      (∃ w : Weights d n, IsMaximizer w ∧ Integral w) ∧
        ∀ v : Weights d n, IsMaximizer v → IsAdditive v ∧ Integral v := by
  sorry

/-- Theorem 1.4. The three-dimensional count at every strictly partial length. -/
theorem partial_three : PartialThree := by
  sorry

/-- Theorem 1.4. Uniform leading term in higher dimensions, up to length n - 1. -/
theorem partial_higher (hd : 4 ≤ d) : PartialHigher d := by
  sorry

/-- Theorem 1.4. The signed second term requires at least two unused letters. -/
theorem partial_correction (hd : 4 ≤ d) : PartialCorrection d := by
  sorry

/-- Corollary 1.5. Every entry on the selected diagonal is strictly positive. -/
theorem near_diagonal (hd : 3 ≤ d) : NearDiagonal d := by
  sorry

end

end ArrayPermanents
