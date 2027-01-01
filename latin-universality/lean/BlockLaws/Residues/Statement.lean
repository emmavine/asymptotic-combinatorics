module

public import BlockLaws.Statement
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
# Congruences for one block of a fixed Latin square

On each axis, colour 0 is the selected set and the omitted colour is
its complement. The three sets are independent and uniform at their
prescribed sizes. The order and all sizes may vary along the sequence.
-/

namespace BlockLaws.Residues

open Finset Filter Real
open scoped Topology

noncomputable section

variable {n : ℕ}

/-- The chosen class and its complement both have proportion at least η. -/
def Interior (n : ℕ) (η : ℝ) (s : Sizes 1) : Prop :=
  (∑ c, s c) = n ∧ ∀ c, η ≤ prob n s c

/-- Count cells whose row, column and symbol are all selected. -/
def count (Q : Square n) (X Y Z : Paint n 1) : ℤ :=
  ∑ x, ∑ y, if X x = some 0 ∧ Y y = some 0 ∧ Z (Q x y) = some 0 then 1 else 0

/-- The probability of residue a for modulus l. -/
def residue (Q : Square n) (s t u : Sizes 1) (l : ℕ) (a : ℤ) : ℝ :=
  draw n s t u (fun X Y Z => a ≡ count Q X Y Z [ZMOD (l:ℤ)])

def centre (n : ℕ) (s t u : Sizes 1) : ℝ :=
  (n:ℝ)^2 * prob n s (some 0) * prob n t (some 0) * prob n u (some 0)

def axisVariance (n : ℕ) (s : Sizes 1) : ℝ :=
  prob n s (some 0) * (1 - prob n s (some 0))

def variance (n : ℕ) (s t u : Sizes 1) : ℝ :=
  axisVariance n s * axisVariance n t * axisVariance n u

/-- Finite population correction for the Fourier profile. -/
def corrected (n : ℕ) (s t u : Sizes 1) : ℝ :=
  ((n:ℝ) / ((n:ℝ) - 1))^2 * variance n s t u

/-- The real form of the periodic Gaussian Fourier series. -/
def profile (n : ℕ) (s t u : Sizes 1) (l : ℕ) (a : ℤ) : ℝ :=
  ∑' j : ℤ, exp (-2 * π^2 * corrected n s t u * (n:ℝ)^2 * (j:ℝ)^2 / (l:ℝ)^2) *
    cos (2 * π * (j:ℝ) * (centre n s t u - a) / (l:ℝ))

/-- Uniform relative error over every residue is equivalent to a modulus
small compared with the order. The sequence of orders need not contain
every integer. -/
def CriticalModulus : Prop :=
  ∀ η : ℝ, 0 < η → ∀ (n l : ℕ → ℕ), Tendsto n atTop atTop →
    ∀ (Q : (m : ℕ) → Square (n m)) (s t u : ℕ → Sizes 1),
    (∀ᶠ m in atTop, Latin (Q m) ∧ Interior (n m) η (s m) ∧
      Interior (n m) η (t m) ∧ Interior (n m) η (u m) ∧ 2 ≤ l m) →
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ a : ℤ,
        |(l m : ℝ) * residue (Q m) (s m) (t m) (u m) (l m) a - 1| ≤ ε) ↔
      Tendsto (fun m => (l m : ℝ) / (n m : ℝ)) atTop (𝓝 0))

/-- Uniform approximation through the transition region, including all
smaller moduli. No convergence of any proportions or of l/n is required. -/
def Transition : Prop :=
  ∀ η B ε : ℝ, 0 < η → 0 < B → 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
    ∀ (Q : Square n) (s t u : Sizes 1), Latin Q →
      Interior n η s → Interior n η t → Interior n η u →
      ∀ l : ℕ, 2 ≤ l → (l:ℝ) ≤ B*n → ∀ a : ℤ,
        |(l:ℝ) * residue Q s t u l a - profile n s t u l a| ≤ ε

example (m : ℕ) (hm : 0 < m) : Interior (2*m) (1/2) (fun _ => m) := by
  constructor
  · simp [Colour,Fintype.card_option,two_mul]
  · intro c
    simp only [prob,Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by field_simp)

example (Q : Square n) (Y Z : Paint n 1) : count Q (fun _ => none) Y Z = 0 := by
  simp [count]

end
end BlockLaws.Residues
