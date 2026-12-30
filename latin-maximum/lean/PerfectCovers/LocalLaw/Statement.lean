module

public import PerfectCovers.Half.Statement
public import PerfectCovers.Half.Incidence
public import PerfectCovers.Groups.Characters

@[expose] public section

/-! Orthogonal projections and the local perturbation estimates for the finite law. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

def mean (U v : Point n) (i : Fin 3) : ℂ :=
  (∑ x, conj (U (i,x))*v (i,x)) / (n:ℂ)

def ratio (U v : Point n) (p : Coord n) : ℂ :=
  conj (U p)*v p / mean U v p.1 - 1

def error (U v : Point n) (p : Coord n) : ℂ := 1 - mean U v p.1 * U p * conj (v p)

def main (U v : Point n) (t : ℝ) : ℂ := (t:ℂ) * ∏ i, mean U v i

def diff (L : Square n) (v : Point n) (p : Cell n) : ℂ := productAt L v p - 1

def star (L : Square n) (v : Point n) (w : Coord n) : ℂ :=
  (∑ p ∈ cells L w, diff L v p)/(n:ℂ)

def row (L : Square n) (e : Point n) (i : Fin 3) (p : Cell n) := e (vertex L p i)

/-- Inputs to the analytic calculation, with an explicit positive order. -/
structure Input (L : Square n) (U v : Point n) (C t : ℝ) : Prop where
  latin : IsLatin L
  cap : 1 ≤ C
  large : 2*C < n
  peak : Frame (graph L) U t
  level : 3/4 ≤ t
  circle : flat v
  rays : Rays C U v

/-- All estimates below are independent of the number of exceptional stars. -/
structure Estimates (L : Square n) (v : Point n) (a : Coord n → G) (r : ℂ)
    (z : Point n) (C : ℝ) : Prop where
  zero : ∑ w, z w = 0
  avg : ‖(n:ℂ)*(r-1) - (∑ p, diff L v p)/(n:ℂ)‖ ≤ 11*C^2/Real.sqrt n
  bound : ‖r-1‖ ≤ 13*C^2/n
  local_bound : ∀ w, (n:ℝ)*‖z w - star L v w‖ ≤
    80*C^2*(1+Real.sqrt (badStar L a w).card)

def Control : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ n : ℕ, 2*C < n → ∀ (L : Square n) (G : Type)
    [AddCommGroup G] [Fintype G] (a : Coord n → G) (χ : AddChar G ℂ)
    (U : Point n) (t : ℝ), Input L U (frequency a χ) C t →
    (badCells L a).card ≤ C*n → Estimates L (frequency a χ) a
      (main U (frequency a χ) t) (ratio U (frequency a χ)) C

def Replace : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ B : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ (L : Square n) (G : Type)
      [AddCommGroup G] [Fintype G] (a : Coord n → G) (E : Finset (Coord n)),
    IsLatin L → E.card ≤ B → (badCells L a).card ≤ C*n →
    (∀ v ∉ E, ((badStar L a v).card : ℝ) ≤ ρ*n) →
    ∀ (χ : AddChar G ℂ) (r : ℂ) (z : Point n), Estimates L (frequency a χ) a r z C →
      ‖conj (χ (∑ v, a v)) * (r^n * ∏ w, (1+z w)) - term L a E χ‖ ≤ δ

theorem constant_example (hn : 0 < n) :
    main (fun _ : Coord n => 1) (fun _ => 1) 1 = 1 ∧
      ∀ p : Coord n, ratio (fun _ => 1) (fun _ => 1) p = 0 := by
  have he : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [main,ratio,mean,he]

end Local

end

end PerfectCovers
