module

public import SteinerMatchings.Laws.Basic
public import SteinerMatchings.Statement

@[expose] public section

/-! Completed densities, Euclidean forms and the square-free test. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox

namespace Laws

variable {d n r : ℕ}

def coefficient (w : Table d n) (x : Word d n) : ℂ :=
  (w x : ℂ) / ((√(n:ℝ))^d : ℝ)

/-- The d-linear extension uses Euclidean vectors in each place. -/
def evaluate (w : Table d n) (z : Fin d → Vec (Fin n)) : ℂ :=
  ∑ x, coefficient w x * ∏ j, z j (x j)

def form (w : Table d n) (z : Vec (Fin n)) : ℂ := evaluate w (fun _ => z)

def linear (z : Vec (Fin n)) : ℂ :=
  ∑ i, z i / (√(n:ℝ) : ℝ)

def power (w : Table d n) (k h : ℕ) (z : Vec (Fin n)) : ℂ :=
  form w z ^ k * linear z ^ h

def test (D : Finset (Fin n)) (z : Vec (Fin n)) : ℂ :=
  ∏ i ∈ Dᶜ, (√(n:ℝ) : ℝ) * z i

def center (n : ℕ) : Vec (Fin n) := fun _ => 1 / (√(n:ℝ) : ℝ)

def completion (d : ℕ) (E : System n) (x : Word d n) : ℝ :=
  if Function.Injective x then
    if univ.image x ∈ E then ((n+1-d : ℕ) : ℝ) else 0
  else 1

/-- Law supported on genuine ordered blocks, without the repeated tuples. -/
def genuine (d : ℕ) (E : System n) (x : Word d n) : ℝ :=
  if Function.Injective x then completion d E x / (n.descFactorial d : ℝ) else 0

end Laws

end

end SteinerMatchings
