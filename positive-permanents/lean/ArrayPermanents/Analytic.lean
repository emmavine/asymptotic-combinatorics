module

public import ArrayPermanents.Statement

@[expose] public section

/-! Stationary sums and two prescribed cells. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

abbrev Coord (d n : ℕ) := Fin d × Fin n
abbrev Point (d n : ℕ) := Coord d n → ℂ

variable {d n : ℕ}

/-- The probability of a cell. -/
def prob (w : Weights d n) (x : Cell d n) : ℝ := w x / (n:ℝ)^(d-1)

def eval (w : Weights d n) (u : Point d n) : ℂ :=
  ∑ x, (prob w x:ℂ) * ∏ i, u (i,x i)

def level (w : Weights d n) (u : Point d n) : ℝ := ‖eval w u‖

def weight (w : Weights d n) (u : Point d n) : ℂ :=
  (level w u:ℂ)^n * ∏ p, conj (u p)

def multiplier (w : Weights d n) : ℝ :=
  if d = 3 then Real.exp (-density w/2) else 1

def capacity (w : Weights d n) : ℝ :=
  if d = 3 then density w else 1

def Rays (M : ℝ) (u v : Point d n) : Prop :=
  ∀ i : Fin d, ∃ c : ℂ, ‖c‖ = 1 ∧ ∑ x, ‖u (i,x) - c*v (i,x)‖^2 ≤ M

def flat (v : Point d n) : Prop := ∀ p, ‖v p‖ = 1

def keep (w : Weights d n) (A : Finset (Point d n)) (K : ℝ) : Finset (Point d n) :=
  A.filter fun u => (n:ℝ)*(1-level w u) ≤ K

/-- Stationary equations in mean square one coordinates. -/
structure Frame (w : Weights d n) (u : Point d n) : Prop where
  size : 0 < n
  square : ∀ i : Fin d, ∑ x, ‖u (i,x)‖^2 = (n:ℝ)
  large : 3/4 ≤ level w u
  le : level w u ≤ 1
  real : eval w u = (level w u:ℂ)
  sup : ∀ p, ‖u p‖ ≤ 1 / level w u
  loss : ∀ i : Fin d, ∑ t, |‖u (i,t)‖^2 - 1| ≤ 8*n*(1-level w u)
  coord : ∀ i t, ∑ x ∈ univ.filter (fun x : Cell d n => x i = t),
    ((n:ℂ)*(prob w x:ℂ)) * (∏ j ∈ univ.erase i, u (j,x j)) =
      (level w u:ℂ)*conj (u (i,t))

/-- A single set of directions works at all finer thresholds.
The phase is chosen so that the value of the form is real. -/
structure Family (w : Weights d n) (C : ℝ) (A : Finset (Point d n)) : Prop where
  bound : 1 ≤ C
  center : (1 : Point d n) ∈ A
  frame : ∀ u ∈ A, Frame w u
  mass : ∀ u ∈ A, ‖weight w u‖ ≤ 1
  centered : ∀ u ∈ A, u ≠ 1 → ∀ i, ∑ x, u (i,x) = 0
  card : A.card ≤ 2*n
  apart : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∀ i,
    ‖∑ x, conj (u (i,x))*v (i,x)‖ ≤ (n:ℝ)/4
  close : ∀ K : ℝ, 0 ≤ K → ∀ u ∈ keep w A K, ∀ v ∈ keep w A K, u ≠ v →
    ∀ i, ‖∑ x, conj (u (i,x))*v (i,x)‖ ≤ C*K
  count : ∀ K : ℝ, 0 ≤ K →
    ((keep w A K).card : ℝ) ≤ capacity w * n + C*(1+K)^2
  round : ∀ K : ℝ, 0 ≤ K → C*K ≤ n → ∀ v : Point d n, flat v →
    (n:ℝ)*(1-‖eval w v‖) ≤ K → ∃ u ∈ keep w A K, Rays (C*K) u v

def StationaryFormula (d : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : Weights d n, Polystochastic w → ∃ A, Family w C A ∧
      ‖(value w:ℂ) - (multiplier w:ℂ) * (∑ u ∈ A, weight w u) / (n:ℂ)‖ ≤ ε

def TwoCells (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n,
    Polystochastic w → ∀ x y, x ≠ y →
      (∑ S ∈ (diagonals d n n).filter (fun S => x ∈ S ∧ y ∈ S), ∏ e ∈ S, w e) ≤
        C * w x * w y * scale d n / ((n:ℝ)^(d-2))^2

end

end ArrayPermanents
