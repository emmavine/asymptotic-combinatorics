module

public import SteinerMatchings.Directions.Center

@[expose] public section

/-! The signed boundary term, with a finite binomial multiplier. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws

namespace Directions

variable {d n r : ℕ} {u v z : Vec (Fin n)} {ε b : ℝ}

/-- Coordinates in the uniform probability normalization. -/
def scaled (v : Vec (Fin n)) (x : Fin n) : ℂ := (√(n:ℝ) : ℝ) * v x

def phase (v : Vec (Fin n)) (x : Fin n) : ℂ :=
  if scaled v x = 0 then 1 else scaled v x / (‖scaled v x‖ : ℂ)

def amplitude (v : Vec (Fin n)) (x : Fin n) := ‖scaled v x‖

def charge (w : Table d n) (k : ℕ) (v : Vec (Fin n)) : ℂ :=
  ((value w v * (1 + (d.choose 2 : ℝ)/n) : ℝ) : ℂ)^k *
    (∏ x, conj (scaled v x)) * ((∑ x, phase v x ^ 2) / (n:ℂ))

def Saturation (d : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, d ≤ N ∧
  ∀ n ≥ N, ∀ E : System n, IsDesign d E → ∀ k : ℕ, n = d*k + 2 →
  ∀ v : Vec (Fin n), Peak (completion d E) (1/4) v → Laws.linear v = 0 →
    ‖charge (completion d E) k v‖ ≤ 1+ε ∧
    (1-γ ≤ (charge (completion d E) k v).re →
      (∀ x, ‖phase v x‖ = 1) ∧
      (∀ x, ‖phase v x - scaled v x‖ ≤ η) ∧
      (1-η)*n ≤ ‖∑ x, phase v x ^ 2‖ ∧
      (n:ℝ) * (∑ x, genuine d E x * ‖(∏ l, phase v (x l)) - 1‖^2) ≤ η)

end Directions

end

end SteinerMatchings
