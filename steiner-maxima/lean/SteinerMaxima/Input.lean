module

public import SteinerMaxima.Statement
public import SteinerMatchings.Laws.Forms

@[expose] public section

/-! Quantitative stability from separated phases on genuine blocks. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings

/-- The arithmetic conditions for the three families. -/
def Family (d p r n : ℕ) (omitZero : Bool) : Prop :=
  (d = 3 ∧ p = 3 ∧ n = 3^r ∧ omitZero = false) ∨
  (d = 3 ∧ p = 2 ∧ n+1 = 2^r ∧ Even r ∧ omitZero = true) ∨
  (d = 4 ∧ p = 2 ∧ n = 2^r ∧ omitZero = false)

def phaseError {n : ℕ} (d : ℕ) (E : System n) (f : Fin n → ℂ) : ℝ :=
  ∑ x : Fin d → Fin n, Laws.genuine d E x * ‖(∏ i, f (x i)) - 1‖^2

structure Phases {n : ℕ} (d : ℕ) (E : System n) (δ : ℝ)
    (S : Finset (Fin n → ℂ)) : Prop where
  many : (1-δ)*(n:ℝ) ≤ S.card
  unit : ∀ f ∈ S, ∀ i, ‖f i‖ = 1
  separate : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
    ‖∑ i, f i * conj (g i)‖ ≤ 3*(n:ℝ)/4
  small : ∀ f ∈ S, phaseError d E f ≤ δ / n

def Reconstruction : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ (d p r : ℕ) (o : Bool), Family d p r n o →
    ∀ E : System n, IsDesign d E →
    ∀ S : Finset (Fin n → ℂ), Phases d E δ S →
    ∃ G : System n, Model d p r o G ∧ ((E \ G).card : ℝ) ≤ η * (n:ℝ)^(d-2)

end

end SteinerMaxima
