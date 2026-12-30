module

public import SteinerMaxima.Profiles.Inequalities

@[expose] public section

/-! The normalized real contribution and the two local estimates used in the count. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {d n p r k : ℕ} {o : Bool} {E G : System n} {v u : Vec (Fin n)} {ε ξ δ γ τ : ℝ}

def term (w : Table d n) (H : Finset (Fin n)) (k : ℕ) (v : Vec (Fin n)) : ℂ :=
  (value w v : ℂ)^k * ∏ x ∈ Hᶜ, conj (Directions.scaled v x)

def score (w : Table d n) (H : Finset (Fin n)) (k : ℕ) (v : Vec (Fin n)) : ℝ :=
  Real.exp (beta d) * (term w H k v).re

theorem score_eq (w : Table d n) (H : Finset (Fin n)) (k : ℕ) (v : Vec (Fin n)) :
    score w H k v = Real.exp (beta d) * value w v ^ k *
      (∏ x ∈ Hᶜ, conj (Directions.scaled v x)).re := by
  rw [score,term,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

def Aligned : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (d p r : ℕ) (o : Bool), Family d p r n o →
  ∀ G : System n, Model d p r o G →
  ∃ seed, Net (completion d G) ε seed ∧ n ≤ seed.card+1 ∧
  ∀ v ∈ seed, ∀ H : Finset (Fin n), H = ∅ ∨ H ∈ G → ∀ k : ℕ, d*k + H.card = n →
    1-100/(n:ℝ) ≤ score (completion d G) H k v

def Useful (d : ℕ) (E : System n) (δ : ℝ) (v : Vec (Fin n)) : Prop :=
  (∀ i, ‖Directions.phase v i - Directions.scaled v i‖ ≤ 1/100) ∧
    phaseError d E (Directions.phase v) ≤ δ / n

def Ceiling : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
  ∀ τ : ℝ, 0 < τ → ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, 3 ≤ d → d ≤ 4 → d ∣ n →
  ∀ E : System n, IsDesign d E →
  ∀ ε : ℝ, ε ≤ 1/100 → ∀ S, Net (completion d E) ε S → ∀ v ∈ S,
    score (completion d E) ∅ (n/d) v ≤ 1+τ ∧
    (1-γ ≤ score (completion d E) ∅ (n/d) v → Useful d E δ v)

end

end SteinerMaxima.Profiles
