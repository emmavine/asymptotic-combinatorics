module

public import Mathlib

@[expose] public section

/-!
# Steiner systems with the most parallel classes

The three exercises at the end state Theorem 1.1. The accompanying
Solution imports proofs with the same names. Only Mathlib is needed
for the definitions and the statements.
-/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- A family of blocks on n labelled points. -/
abbrev System (n : ℕ) := Finset (Finset (Fin n))

variable {n : ℕ}

/-- An S(d-1,d,n). Each set of d-1 points lies in exactly one block. -/
def IsDesign (d : ℕ) (E : System n) : Prop :=
  (∀ B ∈ E, B.card = d) ∧
  ∀ A : Finset (Fin n), A.card + 1 = d → (E.filter fun B => A ⊆ B).card = 1

/-- All points of the chosen blocks are different, including across blocks.
No point of the forbidden set D is used. -/
def Compatible (D : Finset (Fin n)) (M : System n) : Prop :=
  (∀ B ∈ M, Disjoint B D) ∧
  ∀ B ∈ M, ∀ C ∈ M, B ≠ C → Disjoint B C

instance (D : Finset (Fin n)) : DecidablePred (Compatible D) := fun M => by
  unfold Compatible
  infer_instance

/-- A matching is an unordered subset of the given blocks. -/
def matchings (E : System n) (D : Finset (Fin n)) (k : ℕ) : Finset (System n) :=
  (E.powersetCard k).filter (Compatible D)

/-- The number of matchings of size k avoiding D. -/
def count (E : System n) (D : Finset (Fin n)) (k : ℕ) : ℕ :=
  (matchings E D k).card

/-- The order in the denominator is the original order, before r points are forbidden. -/
def mainTerm (d n r k : ℕ) : ℝ :=
  ((n-r).descFactorial (d*k) : ℝ) /
    ((k.factorial : ℝ) * ((d.factorial : ℝ) * ((n+1-d : ℕ) : ℝ)) ^ k)

end

end SteinerMatchings

/-! Extremal parallel classes in Steiner triple and quadruple systems. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings

variable {n : ℕ}

/-- The coordinates name every point once. The projective model omits zero. -/
def Coordinates {p r : ℕ} (omitZero : Bool) (x : Fin n → Fin r → ZMod p) : Prop :=
  Function.Injective x ∧ ∀ y, (∃ i, x i = y) ↔ omitZero = false ∨ y ≠ 0

/-- All d-element sets of sum zero in the specified coordinates. -/
def blocks {p r : ℕ} (d : ℕ) (x : Fin n → Fin r → ZMod p) : System n :=
  (univ.powersetCard d).filter fun B => ∑ i ∈ B, x i = 0

/-- The system admits a labelling as the indicated geometry. -/
def Model (d p r : ℕ) (omitZero : Bool) (E : System n) : Prop :=
  ∃ x : Fin n → Fin r → ZMod p, Coordinates omitZero x ∧ E = blocks d x

/-- For d dividing n, a packing of n/d blocks covers all the points. -/
def classes (d : ℕ) (E : System n) := count E ∅ (n/d)

/-- A maximizer must itself be a Steiner system. -/
def Optimal (d : ℕ) (E : System n) : Prop :=
  IsDesign d E ∧ ∀ F : System n, IsDesign d F → classes d F ≤ classes d E

/-- The asymptotic size, with a factor exp(-1/3) for triples. -/
def scale (d n : ℕ) : ℝ :=
  (if d = 3 then Real.exp (-1/3) else 1) * n * mainTerm d n 0 (n/d)

/-- Existence, exact characterization of all maximizers and a relative estimate. -/
def AtOrder (d p r n : ℕ) (omitZero : Bool) (ε : ℝ) : Prop :=
  (∃ E : System n, Model d p r omitZero E) ∧
  (∀ E : System n, Optimal d E ↔ Model d p r omitZero E) ∧
  ∀ E : System n, Model d p r omitZero E →
    |(classes d E : ℝ) - scale d n| ≤ ε * scale d n

/-- Affine lines over the field of three elements. -/
def AffineTriples : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℕ, n = 3^a →
    AtOrder 3 3 a n false ε

/-- Projective lines over the field of two elements. -/
def ProjectiveTriples : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℕ, n = 4^a - 1 →
    AtOrder 3 2 (2*a) n true ε

/-- Affine planes over the field of two elements. -/
def AffineQuadruples : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℕ, n = 2^a →
    AtOrder 4 2 a n false ε


/-- Part (i), affine orders. -/
theorem affine_triples : AffineTriples := by sorry

/-- Part (i), projective orders. -/
theorem projective_triples : ProjectiveTriples := by sorry

/-- Part (ii), binary affine planes. -/
theorem affine_quadruples : AffineQuadruples := by sorry

end

end SteinerMaxima
