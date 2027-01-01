module

public import BlockLaws.Comparison.Lattice.Conclusion
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

@[expose] public section

namespace BlockLaws.Comparison.Lattice.Intrinsic

noncomputable section

variable {n D i j k : ℕ}

def frequent (A : Array3 n D) (δ : ℝ) : Set (Mark D) :=
  {v | δ*(n:ℝ)^2 ≤ occurrences A v}

def lattice (A : Array3 n D) (δ : ℝ) : Submodule ℤ (Mark D) :=
  Submodule.span ℤ (frequent A δ)

/-- The frequent marks span a full-rank lattice containing all marks. -/
def FullRank (A : Array3 n D) (δ : ℝ) : Prop :=
  Module.finrank ℤ (lattice A δ) = D ∧ ∀ x y z, A x y z ∈ lattice A δ

def onLattice (A : Array3 n D) (δ : ℝ) (x : Output D i j k) : Prop :=
  ∀ c, marks x c ∈ lattice A δ

def index (A : Array3 n D) (δ : ℝ) := (lattice A δ).toAddSubgroup.index

/-- The index of the intersection in the first lattice. -/
def relative (A B : Array3 n D) (δ : ℝ) :=
  (lattice B δ).toAddSubgroup.relIndex (lattice A δ).toAddSubgroup

def density (A : Array3 n D) (δ : ℝ) (l : Mark D)
    (s : Sizes i) (t : Sizes j) (u : Sizes k) (x : Output D i j k) :=
  (index A δ : ℝ)^(i*j*k) * reference A l s t u x

/-- Local estimates on the lattice of frequent marks, in physical coordinates. -/
def IntrinsicLocal : Prop :=
  ∀ (D Λ : ℕ), 0 < D → 1 ≤ Λ → ∀ δ ρ : ℝ, 0 < δ → 0 < ρ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ {i j k : ℕ} (s : Sizes i) (t : Sizes j) (u : Sizes k),
      Valid n s → Valid n t → Valid n u →
      ∀ (A : Array3 n D) (l : Mark D), Bounded A Λ → Lines A l → FullRank A δ →
        (0 < (V A s t u).det) ∧ (0 < index A δ) ∧
        (∀ x, ¬ onLattice A δ x → point A s t u x = 0) ∧
        (∀ x, onLattice A δ x → radiusSq A l s t u x ≤ (scale n ^ 7)^2 →
          0 < point A s t u x ∧
          |point A s t u x - density A δ l s t u x| ≤
            C / scale n ^ 21 * density A δ l s t u x) ∧
        draw n s t u (fun X Y Z =>
          (ρ * scale n ^ 7)^2 < radiusSq A l s t u (free A X Y Z)) ≤
            C * Real.exp (-(c * scale n ^ 14))

/-- Uniform relative error for two arrays whose own frequent marks determine
    the lattices. The common Gram matrix is in the physical coordinates. -/
def IntrinsicOverlap : Prop :=
  ∀ (D Λ : ℕ), 0 < D → 1 ≤ Λ → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ {i j k : ℕ} (s : Sizes i) (t : Sizes j) (u : Sizes k),
      Valid n s → Valid n t → Valid n u →
      ∀ (A B : Array3 n D) (l : Mark D),
      Bounded A Λ → Lines A l → FullRank A δ →
      Bounded B Λ → Lines B l → FullRank B δ → gram A = gram B →
      |overlap A B s t u - factor (relative A B δ) (relative B A δ) i j k| ≤
        C / scale n ^ 21 * factor (relative A B δ) (relative B A δ) i j k

end
end BlockLaws.Comparison.Lattice.Intrinsic
