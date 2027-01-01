module

public import PlexMaximum.Statement
public import PerfectCovers.Rigidity.Statement

@[expose] public section

/-! Rigidity for a convolution power of the finite defect law. -/

namespace PlexMaximum.Rigidity

open Finset NearTransversals
open PerfectCovers (editDistance)
open PerfectCovers.Rigidity (term badCells badStar)
open scoped Classical

noncomputable section

/-- The target phase is raised to the same power as the independent factors. -/
def powerLaw (r : ℕ) {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (L : Square n) (a : Coord n → G) (E : Finset (Coord n)) : ℝ :=
  (∑ χ : AddChar G ℂ, (term L a E χ)^r).re / (Fintype.card G:ℝ)

/-- The local density is fixed before the global defect bound.
The repaired abelian table satisfies the order condition for the prescribed degree. -/
def PowerRigidity (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ C : ℕ, ∃ D : ℝ, 0 < D ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ (L : Square n) (G : Type) [AddCommGroup G] [Fintype G]
      (a : Coord n → G) (E : Finset (Coord n)),
      IsLatin L → Fintype.card G ≤ n+C →
      (∀ i, n ≤ (univ.image (fun x => a (i,x))).card + C) → E.card ≤ C →
      (badCells L a).card ≤ C*n →
      (∀ v ∉ E, ((badStar L a v).card : ℝ) ≤ ρ*n) →
      1/2+δ ≤ powerLaw r L a E →
      ∃ A : Square n, Admissible r A ∧ (editDistance L A:ℝ) ≤ D*n

/-- The ordinary law is recovered at degree one. -/
theorem powerLaw_one {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (L : Square n) (a : Coord n → G) (E : Finset (Coord n)) :
    powerLaw 1 L a E = PerfectCovers.Rigidity.law L a E := by
  simp only [powerLaw, pow_one, PerfectCovers.Rigidity.law]

end

end PlexMaximum.Rigidity
