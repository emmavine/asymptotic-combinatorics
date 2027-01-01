module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Colourings of three sets of letters

The axes have the same size, with separately prescribed colours.
The omitted colour on each axis is `none`.
-/

namespace BlockLaws

open Finset

abbrev Colour (i : ℕ) := Option (Fin i)
abbrev Sizes (i : ℕ) := Colour i → ℕ
abbrev Paint (n i : ℕ) := Fin n → Colour i
abbrev Mark (D : ℕ) := Fin D → ℤ
abbrev Array3 (n D : ℕ) := Fin n → Fin n → Fin n → Mark D
abbrev Pair (D i j : ℕ) := Fin D × Fin i × Fin j
abbrev Block (D i j k : ℕ) := Pair D i j × Fin k
abbrev Full (D i j k : ℕ) := Fin D × Colour i × Colour j × Colour k

variable {n D i j k : ℕ}

noncomputable section

/-- Independent samples on a finite set. -/
def iid {α β : Type} [Fintype α] (p : β → ℝ) (X : α → β) : ℝ :=
  ∏ x, p (X x)

/-- A finite real expectation. -/
def avg {α : Type} [Fintype α] (p f : α → ℝ) : ℝ :=
  ∑ x, p x * f x

def mass {α : Type} [Fintype α] (p : α → ℝ) (S : α → Prop) : ℝ := by
  classical
  exact ∑ x, if S x then p x else 0

def IsLaw {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def prob (n : ℕ) (s : Sizes i) (a : Colour i) : ℝ := (s a : ℝ) / n

def hit (a b : Colour i) : ℝ := if a = b then 1 else 0

def dev (p : Colour i → ℝ) (a : Colour i) (b : Fin i) : ℝ :=
  hit a (some b) - p (some b)

def cov (p : Colour i → ℝ) (a b : Fin i) : ℝ :=
  (if a = b then p (some a) else 0) - p (some a) * p (some b)

def weight (v : Mark D) : ℝ := ∑ d, |(v d : ℝ)|

def Bounded (A : Array3 n D) (L : ℝ) : Prop :=
  (∀ y z, ∑ x, weight (A x y z) ≤ L) ∧
  (∀ x z, ∑ y, weight (A x y z) ≤ L) ∧
  (∀ x y, ∑ z, weight (A x y z) ≤ L)

def Lines (A : Array3 n D) (l : Mark D) : Prop :=
  (∀ y z d, ∑ x, A x y z d = l d) ∧
  (∀ x z d, ∑ y, A x y z d = l d) ∧
  (∀ x y d, ∑ z, A x y z d = l d)

def gram (A : Array3 n D) (d e : Fin D) : ℝ :=
  (∑ x, ∑ y, ∑ z, (A x y z d : ℝ) * A x y z e) / (n : ℝ)^2

def slice (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (X : Paint n i) (Y : Paint n j) (z : Fin n) (u : Pair D i j) : ℝ :=
  ∑ x, ∑ y, (A x y z u.1 : ℝ) * dev p (X x) u.2.1 * dev q (Y y) u.2.2

def pairCov (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (u v : Pair D i j) : ℝ :=
  gram A u.1 v.1 * cov p u.2.1 v.2.1 * cov q u.2.2 v.2.2

/-- Simultaneous control of the slices and their empirical second moments. -/
def Good (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (H C : ℝ) (X : Paint n i) (Y : Paint n j) : Prop :=
  (∀ z, ∑ u, |slice A p q X Y z u| ≤ C * Real.sqrt n * H) ∧
  ∀ u v, |(∑ z, slice A p q X Y z u * slice A p q X Y z v) / (n : ℝ)^2 -
    pairCov A p q u v| ≤ C * H^3 / Real.sqrt n

end
end BlockLaws
