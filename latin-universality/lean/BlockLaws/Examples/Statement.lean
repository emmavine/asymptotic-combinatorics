module

public import BlockLaws.Model.Latin

@[expose] public section

/-!
# Block statistics for synchronized Latin squares

All squares in one family see the same three colourings. The three
colourings themselves are sampled independently with prescribed sizes.
-/

namespace BlockLaws.Examples

open Finset

abbrev Family (n D : ℕ) := Fin D → Square n

variable {n D i j k : ℕ}

def LatinFamily (S : Family n D) : Prop := ∀ d, Latin (S d)

def synchronized (S : Family n D) : Array3 n D :=
  fun x y z d => if S d x y = z then 1 else 0

def agreeing (S : Family n D) (d e : Fin D) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => S d p.1 p.2 = S e p.1 p.2)

/-- A private cell has a symbol unique to this square at this cell. -/
def proper (S : Family n D) (d : Fin D) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => ∀ e, d ≠ e → S d p.1 p.2 ≠ S e p.1 p.2)

def Orthogonal (A B : Square n) : Prop :=
  Function.Bijective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2))

structure MOLS (S : Family n D) : Prop where
  latin : LatinFamily S
  pairwise : ∀ d e, d ≠ e → Orthogonal (S d) (S e)

/-- Count the cells meeting the three colour restrictions in square b.1. -/
def blocks (S : Family n D) (X : Paint n i) (Y : Paint n j) (Z : Paint n k)
    (b : Full D i j k) : ℤ :=
  ∑ x, ∑ y, if X x = b.2.1 ∧ Y y = b.2.2.1 ∧ Z (S b.1 x y) = b.2.2.2 then 1 else 0

/-- An array with a single mark arising as a Latin incidence array. -/
def Encoded (A : Array3 n 1) : Prop :=
  ∃ L : Square n, Latin L ∧ A = incidence L

noncomputable section

def agreement (S : Family n D) (d e : Fin D) : ℝ :=
  ((agreeing S d e).card : ℝ) / (n : ℝ)^2

def Private (S : Family n D) (δ : ℝ) : Prop :=
  ∀ d, δ * (n : ℝ)^2 ≤ (proper S d).card

def jointLaw (S : Family n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : (Full D i j k → ℤ) → Prop) : ℝ :=
  draw n s t u (fun X Y Z => E (blocks S X Y Z))

def JointBound (S T : Family n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (ε : ℝ) : Prop :=
  ∀ E, |jointLaw S s t u E - jointLaw T s t u E| ≤ ε

/-- Families with the same agreement matrix and many private cells. -/
def FamilyLaw : Prop :=
  ∀ (D : ℕ), 0 < D → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ {i j k : ℕ}
      (s : Sizes i) (t : Sizes j) (u : Sizes k), Valid n s → Valid n t → Valid n u →
      ∀ S T : Family n D, LatinFamily S → LatinFamily T → Private S δ → Private T δ →
        agreement S = agreement T → JointBound S T s t u (C / scale n ^ 21)

/-- The only family parameter in this comparison is its size. -/
def MolsLaw : Prop :=
  ∀ (D : ℕ), 0 < D →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ {i j k : ℕ}
      (s : Sizes i) (t : Sizes j) (u : Sizes k), Valid n s → Valid n t → Valid n u →
      ∀ S T : Family n D, MOLS S → MOLS T → JointBound S T s t u (C / scale n ^ 21)

/-- Allows the two Latin encodings to come from different constructions. -/
def EncodedLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ {i j k : ℕ}
    (s : Sizes i) (t : Sizes j) (u : Sizes k), Valid n s → Valid n t → Valid n u →
    ∀ A B : Array3 n 1, Encoded A → Encoded B → SameLawBound A B s t u (C / scale n ^ 21)

end
end BlockLaws.Examples
