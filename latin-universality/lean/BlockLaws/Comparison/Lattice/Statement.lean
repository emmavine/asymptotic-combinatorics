module

public import BlockLaws.Comparison.Conclusion
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset Matrix

noncomputable section

variable {n D i j k : ℕ}

abbrev Output (D i j k : ℕ) := Block D i j k → ℤ
abbrev Cell (i j k : ℕ) := Fin i × Fin j × Fin k

def realMark (v : Mark D) : Fin D → ℝ := fun d => v d

/-- An integral embedding of the mark coordinates that is invertible over the reals. -/
structure Frame (D : ℕ) where
  map : Mark D →+ Mark D
  basis : Matrix (Fin D) (Fin D) ℝ
  unit : IsUnit basis.det
  cast_map : ∀ v, realMark (map v) = basis.mulVec (realMark v)

def Frame.array (U : Frame D) (T : Array3 n D) : Array3 n D :=
  fun x y z => U.map (T x y z)

/-- The hypotheses of the unit-lattice theorem in a chosen integral basis. -/
def Presented (A : Array3 n D) (l : Mark D) (U : Frame D) (L δ : ℝ) : Prop :=
  ∃ (T : Array3 n D) (e : Mark D), A = U.array T ∧ l = U.map e ∧
    Bounded T L ∧ Lines T e ∧ Generates T L δ

/-- Representatives in the coordinates of the first frame, modulo the
    intersection with the second lattice. The class test is on integer marks. -/
structure Representatives (U W : Frame D) (M m : ℕ) where
  pos : 0 < m
  size : m ≤ M
  rep : Fin m → Mark D
  bound : ∀ r d, |(rep r d : ℝ)| ≤ M
  classes : ∀ x : Mark D, ∃! r : Fin m, ∃ y : Mark D, U.map (x - rep r) = W.map y

def support (A : Array3 n D) (i j k : ℕ) : Finset (Output D i j k) :=
  univ.image (observe (i := i) (j := j) (k := k) A)

/-- Sum of pointwise minima. On arrays with the same line sums it also
    equals the overlap on the complete tables. -/
def overlap (A B : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k) : ℝ :=
  ∑ x ∈ support A i j k ∪ support B i j k, min (point A s t u x) (point B s t u x)

def factor (m r i j k : ℕ) : ℝ := 1 / (max m r : ℝ) ^ (i*j*k)

/-- Uniform relative error for different integral lattices in bounded coordinates. -/
def LatticeOverlap : Prop :=
  ∀ (D : ℕ), 0 < D → ∀ (L δ : ℝ) (M : ℕ), 1 ≤ L → 0 < δ → 1 ≤ M →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ {i j k : ℕ} (s : Sizes i) (t : Sizes j) (u : Sizes k),
      Valid n s → Valid n t → Valid n u →
      ∀ (A B : Array3 n D) (l : Mark D) (U W : Frame D) {m r : ℕ},
      Presented A l U L δ → Presented B l W L δ → gram A = gram B →
      Representatives U W M m → Representatives W U M r →
      |overlap A B s t u - factor m r i j k| ≤ C / scale n ^ 21 * factor m r i j k

end
end BlockLaws.Comparison.Lattice
