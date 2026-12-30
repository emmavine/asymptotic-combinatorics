module

public import Mathlib

@[expose] public section

/-!
# Large matchings in Steiner systems of codimension one

The exercises at the end of the file state Theorems 1.1 and 1.2 and
Corollary 1.3. In each case the order threshold may depend on the
fixed block size. The statements assume that the given system exists.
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

/-- Uniform relative error for at most R forbidden points and at least three
further points left uncovered. The size k may be zero. -/
def ThreeFree (d : ℕ) : Prop :=
  ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, d ≤ N ∧
    ∀ n ≥ N, ∀ E : System n, IsDesign d E →
    ∀ D : Finset (Fin n), D.card ≤ R → ∀ k : ℕ, d*k + D.card + 3 ≤ n →
      |(count E D k : ℝ) - mainTerm d n D.card k| ≤ ε * mainTerm d n D.card k

/-- Exactly two free points and no forbidden point. The lower constant
depends only on the block size. -/
def TwoFree (d : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, d ≤ N ∧
    ∀ n ≥ N, ∀ E : System n, IsDesign d E → ∀ k : ℕ, n = d*k + 2 →
      δ * mainTerm d n 0 k ≤ (count E ∅ k : ℝ) ∧
      (count E ∅ k : ℝ) ≤ (2+ε) * mainTerm d n 0 k

/-- Existence at the full integral bound for residues at least two,
and one block below it for residues zero and one. -/
def LargeMatching (d : ℕ) : Prop :=
  ∃ N : ℕ, d ≤ N ∧ ∀ n ≥ N, ∀ E : System n, IsDesign d E →
    (matchings E ∅ (if 2 ≤ n % d then n / d else n / d - 1)).Nonempty

/-- Theorem 1.1. At least three free points in addition to the forbidden set. -/
theorem three_free (d : ℕ) (hd : 4 ≤ d) : ThreeFree d := by
  sorry

/-- Theorem 1.2. The two uncovered points are not prescribed. The lower constant
precedes the tolerance for the upper estimate. -/
theorem two_free (d : ℕ) (hd : 4 ≤ d) : TwoFree d := by
  sorry

/-- Corollary 1.3. A matching of the stated size exists at every sufficiently large order
for which the system exists. -/
theorem large_matching (d : ℕ) (hd : 4 ≤ d) : LargeMatching d := by
  sorry

end

end SteinerMatchings
