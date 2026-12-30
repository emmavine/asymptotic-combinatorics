module

public import SteinerMatchings.Sectors.Estimates
public import NearTransversals.ProjectedRead

@[expose] public section

/-! Readings of words in the orthogonal variables, including forbidden points. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Sectors

variable {n : ℕ}

def cross (v z : Vec (Fin n)) (i : Fin n) : ℂ :=
  (√(n:ℝ):ℂ) * across v z i

def word {ι : Type} (m : ℕ) (v : Vec (Fin n)) (s : Finset ι) (f : ι → Fin n)
    (z : Vec (Fin n)) : ℂ := (∏ i ∈ s, cross v z (f i)) * herm v z ^ (m-s.card)

def deviation (D : Finset (Fin n)) (v : Vec (Fin n)) (i : Fin n) : ℝ :=
  Words.defect (Directions.scaled v i) + if i ∈ D then 1 else 0

def WordBound : Prop :=
  ∀ (n M : ℕ) (β : ℝ), SmallScale n M β →
  ∀ (D : Finset (Fin n)) (v : Vec (Fin n)), energy v = 1 →
  (∀ i, Directions.amplitude v i ≤ 2) →
  ∀ {ι : Type} (s : Finset ι) (f : ι → Fin n), s.card + D.card ≤ 3*M →
    ‖Localization.bracket (n-D.card) (word (n-D.card) v s f) (Laws.test D)‖ ≤
      256^(s.card + D.card) * ∏ x ∈ Words.singles (Words.hist s f), (β + deviation D v x)

def AxisValue : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (D : Finset (Fin n)) (v : Vec (Fin n)),
    Localization.bracket (n-D.card) (fun z => herm v z ^ (n-D.card)) (Laws.test D) =
      ∏ x ∈ Dᶜ, conj (Directions.scaled v x)

end Sectors

end

end SteinerMatchings
