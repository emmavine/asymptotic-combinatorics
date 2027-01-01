module

public import PerfectCovers.Groups.Statement

@[expose] public section

/-! A finite defect law with full exceptional stars and independent ordinary trials. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped Classical

noncomputable section

namespace Rigidity

open scoped ComplexConjugate

variable {n : ℕ} {G : Type} [AddCommGroup G]
variable (L : Square n) (a : Coord n → G) (E : Finset (Coord n))

def vertex (p : Cell n) (i : Fin 3) : Coord n :=
  (i, put 0 p.1 p.2 (L p.1 p.2) i)

def cells (v : Coord n) : Finset (Cell n) :=
  univ.filter fun p => vertex L p v.1 = v

def ordinary : Finset (Cell n) :=
  univ.filter fun p => ∀ i, vertex L p i ∉ E

def defect (p : Cell n) : G := ∑ i, a (vertex L p i)

def badCells : Finset (Cell n) := univ.filter fun p => defect L a p ≠ 0

def badStar (v : Coord n) : Finset (Cell n) := (cells L v).filter fun p => defect L a p ≠ 0

def starFactor (χ : AddChar G ℂ) (v : Coord n) : ℂ :=
  1 + (∑ p ∈ cells L v, (χ (defect L a p) - 1)) / (n:ℂ)

def cellFactor (χ : AddChar G ℂ) (p : Cell n) : ℂ := 1 + (χ (defect L a p) - 1) / (n:ℂ)

def term (χ : AddChar G ℂ) : ℂ :=
  conj (χ (∑ v, a v)) * (∏ v ∈ E, starFactor L a χ v) *
    ∏ p ∈ ordinary L E, cellFactor L a χ p

def law [Fintype G] : ℝ :=
  (∑ χ : AddChar G ℂ, term L a E χ).re / (Fintype.card G:ℝ)

theorem vertex_row (p : Cell n) : vertex L p 0 = (0,p.1) := rfl
theorem vertex_column (p : Cell n) : vertex L p 1 = (1,p.2) := rfl
theorem vertex_symbol (p : Cell n) : vertex L p 2 = (2,L p.1 p.2) := rfl

theorem defect_zero (p : Cell n) : defect L (fun _ => (0:G)) p = 0 := by simp [defect]

theorem ordinary_empty : ordinary L ∅ = univ := by simp [ordinary]

end Rigidity

open Rigidity

/-- The permissible local defect rate is fixed before the global defect bound. -/
def DefectRigidity : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ C : ℕ, ∃ D : ℝ, 0 < D ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ (L : Square n) (G : Type) [AddCommGroup G] [Fintype G]
      (a : Coord n → G) (E : Finset (Coord n)),
      IsLatin L → Fintype.card G ≤ n+C →
      (∀ i, n ≤ (univ.image (fun x => a (i,x))).card + C) → E.card ≤ C →
      (badCells L a).card ≤ C*n →
      (∀ v ∉ E, ((badStar L a v).card : ℝ) ≤ ρ*n) →
      1/2+δ ≤ law L a E →
      ∃ A : Square n, Admissible A ∧ (editDistance L A:ℝ) ≤ D*n

end

end PerfectCovers
