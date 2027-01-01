module

public import BlockLaws.Statement

@[expose] public section

namespace BlockLaws.Balance

open Finset

variable {n D i j k : ℕ}

noncomputable section


/-- A simple strength-two orthogonal array with three columns and index r,
represented by its incidence function. -/
def Simple (A : Array3 n 1) (r : ℕ) : Prop :=
  Lines A (fun _ => (r:ℤ)) ∧ ∀ x y z, A x y z 0 = 0 ∨ A x y z 0 = 1

/-- All complete tables from this class agree in total variation up to the stated error. -/
def SimpleBound : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ {i j k : ℕ} (s : Sizes i) (t : Sizes j) (u : Sizes k),
      Valid n s → Valid n t → Valid n u →
      ∀ A B : Array3 n 1, Simple A r → Simple B r →
        SameLawBound A B s t u (C / scale n ^ 21)

/-- Here i+1 is the number of classes on each axis. -/
def mainTerm (n i r : ℕ) : ℝ :=
  Real.sqrt (((i:ℝ)+1) ^ (3*(i+1)*i^2)) /
    ((n:ℝ) * Real.sqrt (2 * Real.pi * r)) ^ (i^3)

/-- Every block of the complete table has the same count. -/
def probability (A : Array3 n 1) (i m x : ℕ) : ℝ :=
  law A (fun _ : Colour i => m) (fun _ : Colour i => m)
    (fun _ : Colour i => m) (fun T => ∀ b, T b = (x:ℤ))

/-- The arithmetic condition is written as an equality fixing the common count x. -/
def Balanced : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ i m x : ℕ, 1 ≤ i → n = (i+1)*m → (i+1)^40 ≤ n → r*n^2 = (i+1)^3*x →
      ∀ A : Array3 n 1, Simple A r →
        0 < probability A i m x ∧
        |probability A i m x - mainTerm n i r| ≤ C / scale n ^ 21 * mainTerm n i r

/-- Writing the Latin square estimate with the exact finite population normalization. -/
def correctedTerm (n i : ℕ) : ℝ :=
  mainTerm n i 1 * (1 - 1/(n:ℝ)) ^ (i^3)

def LatinBalanced : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
    ∀ i m x : ℕ, 1 ≤ i → n = (i+1)*m → (i+1)^40 ≤ n → n^2 = (i+1)^3*x →
      ∀ L : Square n, Latin L →
        0 < probability (incidence L) i m x ∧
        |probability (incidence L) i m x - correctedTerm n i| ≤
          C / scale n ^ 21 * correctedTerm n i

example : Simple (incidence (fun _ _ : Fin 1 => 0)) 1 := by
  constructor
  · simp [Lines, incidence]
  · simp [incidence]

end
end BlockLaws.Balance
