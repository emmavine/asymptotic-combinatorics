module

public import BlockLaws.Model.Scale
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace BlockLaws

open Finset

variable {n D i j k : ℕ}

noncomputable section


/-- The extra coordinates record the counts in the last margin. -/
abbrev Coord (D i j k : ℕ) := Block D i j k ⊕ Fin k

abbrev Slices (n D i j : ℕ) := Fin n → Pair D i j → ℝ

def marginCov (r : Colour k → ℝ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of (cov r)

def joint (n : ℕ) (B : Matrix (Block D i j k) (Block D i j k) ℝ)
    (r : Colour k → ℝ) : Matrix (Coord D i j k) (Coord D i j k) ℝ :=
  Matrix.fromBlocks (((n : ℝ)^2) • B) 0 0 ((n : ℝ) • marginCov r)

/-- Contribution of one last-axis letter to the unscaled centred vector. -/
def observation (U : Slices n D i j) (r : Colour k → ℝ) (z : Fin n) (c : Colour k) :
    Coord D i j k → ℝ :=
  Sum.elim (fun b => U z b.1 * dev r c b.2) (dev r c)

/-- A single colour contribution in the margin problem. -/
def marginObs (n : ℕ) (r : Colour k → ℝ) (_ : Fin n) (c : Colour k) : Fin k → ℝ :=
  dev r c

def ss {ι : Type} [Fintype ι] (r : Colour k → ℝ)
    (F : Fin n → Colour k → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ z, avg r (fun c => (x ⬝ᵥ F z c)^2)

def centred {ι : Type} [Fintype ι] (r : Colour k → ℝ)
    (F : Fin n → Colour k → ι → ℝ) : Prop :=
  ∀ z x, avg r (fun c => x ⬝ᵥ F z c) = 0

def rawTarget (n : ℕ) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) : Coord D i j k → ℝ :=
  Sum.elim (fun b => (x b : ℝ) - mean n l s t u b) (fun _ => 0)

def rawTilt (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) : Coord D i j k → ℝ :=
  Sum.elim (fun b => ((V A s t u)⁻¹.mulVec (deltaVec n l s t u x)) b / n) (fun _ => 0)


end
end BlockLaws
