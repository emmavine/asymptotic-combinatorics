module

public import BlockLaws.Model.Scale
public import BlockLaws.Model.Joint
public import BlockLaws.Transform.Central
public import BlockLaws.Tilt.Conclusion

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

/-- Scales in unnormalized Fourier coordinates. -/
def size (n : ℕ) := scale n ^ 4
def cut (n : ℕ) := scale n ^ 7
def small (n : ℕ) (K C : ℝ) := 4 * K * C / scale n ^ 35
def bad (n : ℕ) := Real.exp (-(4 * cut n ^ 2))
def outer (n : ℕ) (c : ℝ) := 4 * Real.exp (-(c * scale n ^ 14))
def unitErr (n : ℕ) := 1 / scale n ^ 21
def factor (K C T : ℝ) := 4 * T * K * C + 4
def allowance (n : ℕ) (K C T : ℝ) := factor K C T / scale n ^ 21
def entry (n : ℕ) (K : ℝ) := K * (n : ℝ) ^ 2

def axis (n : ℕ) (u : Sizes k) := (n : ℝ) • marginCov (prob n u)

def both (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k) :=
  joint n (V A s t u) (prob n u)

def oneReader (n : ℕ) (u : Sizes k) (_ : Unit) := marginObs n (prob n u)
def oneProb (_ : Unit) : ℝ := 1
def oneEvent (n : ℕ) (u : Sizes k) (_ : Unit) := Fits (n := n) u

/-- Finite scale checks independent of the array. -/
structure Widths (n : ℕ) (K C T : ℝ) : Prop where
  hn : 0 < n
  hk : 1 ≤ K
  hc : 1 ≤ C
  ht : 1 ≤ T
  hh : 1 ≤ size n
  hH : 1 ≤ cut n
  radius : cut n ^ 2 * size n ^ 2 ≤ n
  block : K * size n ^ 3 * cut n / n ≤ Real.pi
  margin : K * size n * cut n / Real.sqrt n ≤ Real.pi
  error : 0 ≤ small n K C
  tiny : small n K C ≤ 1 / 8
  local_bound : T * small n K C * cut n ^ 2 ≤ 1
  perturb : K * C * size n ^ 6 * cut n ^ 3 / Real.sqrt n ≤ small n K C
  score : 4 * K * C * size n ^ 3 * cut n ^ 2 / Real.sqrt n ≤ small n K C
  single : 2 * K * size n * cut n / Real.sqrt n ≤ small n K C
  full_bound : allowance n K C T ≤ 1 / 8
  large_entry : 1 ≤ entry n K

/-- The good-event estimate and the two finite covariance bounds. -/
structure Setup (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j)
    (u : Sizes k) (K C T : ℝ) : Prop where
  widths : Widths n K C T
  hs : Valid n s
  ht : Valid n t
  hu : Valid n u
  lines : Lines A l
  matrix : Covariance.Bounds A (prob n s) (prob n t) (prob n u) (size n) K
  loss : lost A s t (cut n) C ≤ bad n
  expand : ExpansionAt T

def screened (A : Array3 n D) (s : Sizes i) (t : Sizes j) (C : ℝ) :=
  held A s t (cut n) C

def portion (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) (C : ℝ) :=
  combined A s t u x (cut n) C

/-- The average bound from large block frequencies, before restricting
the first two colourings to the good event. -/
def Suppression (A : Array3 n D) (s : Sizes i) (t : Sizes j) (C c : ℝ) : Prop :=
  ∀ (v : Pair D i j → ℝ) (b : ℝ), (∀ e, |v e| ≤ Real.pi) →
    (∃ e, 1 / (4 * C * Real.sqrt n * cut n) < |v e|) →
    avg (uniform n s) (fun X => avg (uniform n t) (fun Y =>
      Real.exp (-High.loss A v b X Y / (4 * size n ^ 2)))) ≤
        Real.exp (-(c * scale n ^ 14))

theorem square_cut (n : ℕ) : cut n ^ 2 = scale n ^ 14 := by
  rw [cut,← pow_mul]

theorem unitErr_pos (hn : 0 < n) : 0 < unitErr n := by
  have := scale_pos hn
  unfold unitErr
  positivity

end
end BlockLaws.Resolution
