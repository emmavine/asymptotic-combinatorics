module

public import Mathlib

@[expose] public section

/-! Matchings in Steiner systems of codimension one. -/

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

@[simp] theorem mem_matchings {E M : System n} {D : Finset (Fin n)} {k : ℕ} :
    M ∈ matchings E D k ↔ (M ⊆ E ∧ M.card = k) ∧ Compatible D M := by
  simp [matchings]

@[simp] theorem count_zero (E : System n) (D : Finset (Fin n)) :
    count E D 0 = 1 := by
  have he : Compatible D ∅ := by simp [Compatible]
  simp [count, matchings, Finset.filter_singleton, he]

@[simp] theorem mainTerm_zero (d n r : ℕ) : mainTerm d n r 0 = 1 := by
  simp [mainTerm]

theorem mainTerm_pos {d n r k : ℕ} (hd : d ≤ n) (hk : d*k + r ≤ n) :
    0 < mainTerm d n r k := by
  have h : 0 < (n-r).descFactorial (d*k) := Nat.descFactorial_pos.mpr (by omega)
  have h' : 0 < n + 1 - d := by omega
  unfold mainTerm
  positivity

end

end SteinerMatchings
