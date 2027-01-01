module

public import BlockLaws.Sampling
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace BlockLaws

open Finset Matrix

variable {n D i j k : ℕ}

noncomputable section

/-- Number of positions carrying a given mark. -/
def occurrences (A : Array3 n D) (v : Mark D) : ℕ :=
  ∑ x, ∑ y, ∑ z, if A x y z = v then 1 else 0

/-- Every coordinate vector is a short integral combination of frequent marks. -/
def Generates (A : Array3 n D) (L δ : ℝ) : Prop :=
  ∀ d : Fin D, ∃ m : ℕ, ∃ v : Fin m → Mark D, ∃ c : Fin m → ℤ,
    (∀ a, δ * (n : ℝ)^2 ≤ occurrences A (v a)) ∧ (∑ a, |(c a : ℝ)|) ≤ L ∧
      ∀ e : Fin D, (∑ a, c a * v a e) = if d = e then 1 else 0

def covariance (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (r : Colour k → ℝ) : Matrix (Block D i j k) (Block D i j k) ℝ :=
  Matrix.of (fun a b => pairCov A p q a.1 b.1 * cov r a.2 b.2)

def mean (n : ℕ) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (b : Block D i j k) : ℝ :=
  (l b.1.1 : ℝ) * (n : ℝ)^2 * prob n s (some b.1.2.1) *
    prob n t (some b.1.2.2) * prob n u (some b.2)

def deltaVec (n : ℕ) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) (b : Block D i j k) : ℝ :=
  ((x b : ℝ) - mean n l s t u b) / n

def V (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k) :=
  covariance A (prob n s) (prob n t) (prob n u)

def radiusSq (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) : ℝ :=
  let z := deltaVec n l s t u x
  z ⬝ᵥ (V A s t u)⁻¹.mulVec z

/-- A Gaussian density evaluated on a grid with spacing 1/n. -/
def reference (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) : ℝ :=
  Real.exp (-radiusSq A l s t u x / 2) /
    (((n : ℝ) * Real.sqrt (2 * Real.pi)) ^ Fintype.card (Block D i j k) *
      Real.sqrt (V A s t u).det)

/-- Relative local approximation and exponential tail in lattice coordinates. -/
def LocalLaw : Prop :=
  ∀ (D : ℕ), 0 < D → ∀ L δ ρ : ℝ, 1 ≤ L → 0 < δ → 0 < ρ → ρ ≤ 1 →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ {i j k : ℕ} (s : Sizes i) (t : Sizes j) (u : Sizes k),
      Valid n s → Valid n t → Valid n u →
      ∀ (A : Array3 n D) (l : Mark D), Bounded A L → Lines A l → Generates A L δ →
        (0 < (V A s t u).det) ∧
        (∀ x, radiusSq A l s t u x ≤ (scale n ^ 7)^2 →
          0 < point A s t u x ∧
          |point A s t u x - reference A l s t u x| ≤
            C / scale n ^ 21 * reference A l s t u x) ∧
        draw n s t u (fun X Y Z =>
          (ρ * scale n ^ 7)^2 < radiusSq A l s t u (free A X Y Z)) ≤
            C * Real.exp (-(c * scale n ^ 14))

def UniversalLaw : Prop :=
  ∀ (D : ℕ), 0 < D → ∀ L δ : ℝ, 1 ≤ L → 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ {i j k : ℕ}
      (s : Sizes i) (t : Sizes j) (u : Sizes k), Valid n s → Valid n t → Valid n u →
      ∀ (A A' : Array3 n D) (l : Mark D),
        Bounded A L → Lines A l → Generates A L δ →
        Bounded A' L → Lines A' l → Generates A' L δ →
        gram A = gram A' → SameLawBound A A' s t u (C / scale n ^ 21)

end
end BlockLaws
