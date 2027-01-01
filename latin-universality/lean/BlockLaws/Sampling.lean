module

public import BlockLaws.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace BlockLaws

open Finset

abbrev Square (n : ℕ) := Fin n → Fin n → Fin n

variable {n D i j k : ℕ}

/-- The two bijectivity conditions for a Latin square. -/
def Latin (L : Square n) : Prop :=
  (∀ x, Function.Bijective (L x)) ∧ (∀ y, Function.Bijective fun x => L x y)

def incidence (L : Square n) : Array3 n 1 :=
  fun x y z _ => if L x y = z then 1 else 0

def countColour (X : Paint n i) (a : Colour i) : ℕ :=
  (univ.filter (fun x => X x = a)).card

def Fits (s : Sizes i) (X : Paint n i) : Prop := countColour X = s

instance (s : Sizes i) : DecidablePred (Fits (n := n) s) := fun X => by
  unfold Fits
  infer_instance

/-- All assignments with these labelled class sizes. -/
def assignments (n : ℕ) (s : Sizes i) : Finset (Paint n i) := univ.filter (Fits s)

/-- One coordinate of the full table is the signed sum of marks in that block. -/
def table (A : Array3 n D) (X : Paint n i) (Y : Paint n j) (Z : Paint n k)
    (b : Full D i j k) : ℤ :=
  ∑ x, ∑ y, ∑ z, if X x = b.2.1 ∧ Y y = b.2.2.1 ∧ Z z = b.2.2.2 then A x y z b.1 else 0

def inject (b : Block D i j k) : Full D i j k :=
  (b.1.1, some b.1.2.1, some b.1.2.2, some b.2)

def free (A : Array3 n D) (X : Paint n i) (Y : Paint n j) (Z : Paint n k)
    (b : Block D i j k) : ℤ :=
  table A X Y Z (inject b)

noncomputable section

def uniform (n : ℕ) (s : Sizes i) (X : Paint n i) : ℝ :=
  if Fits s X then 1 / ((assignments n s).card : ℝ) else 0

/-- The three colourings are uniform and independent. -/
def draw (n : ℕ) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : Paint n i → Paint n j → Paint n k → Prop) : ℝ :=
  avg (uniform n s) (fun X => avg (uniform n t) (fun Y => mass (uniform n u) (E X Y)))

def law (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : (Full D i j k → ℤ) → Prop) : ℝ :=
  draw n s t u (fun X Y Z => E (table A X Y Z))

def point (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (v : Block D i j k → ℤ) : ℝ :=
  draw n s t u (fun X Y Z => free A X Y Z = v)

/-- Powers 4, 7 and 20 of this parameter are n^(1/40), n^(7/160) and n^(1/8). -/
def scale (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 160 : ℝ)

/-- The number of colours is i + 1 and every class has proportion at least n^(-1/40). -/
def Valid (n : ℕ) (s : Sizes i) : Prop :=
  1 ≤ i ∧ (∑ a, s a) = n ∧ ∀ a, 1 ≤ scale n ^ 4 * prob n s a

def SameLawBound (A A' : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (δ : ℝ) : Prop :=
  ∀ E, |law A s t u E - law A' s t u E| ≤ δ

/-- Total variation on the complete table, tested against arbitrary events. -/
def LatinUniversality : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ {i j k : ℕ}
    (s : Sizes i) (t : Sizes j) (u : Sizes k), Valid n s → Valid n t → Valid n u →
    ∀ L L' : Square n, Latin L → Latin L' →
      SameLawBound (incidence L) (incidence L') s t u (C / (n : ℝ) ^ (1 / 8 : ℝ))

end

end BlockLaws
