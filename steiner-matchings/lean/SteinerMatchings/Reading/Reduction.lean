module

public import SteinerMatchings.Reading
public import SteinerMatchings.Design.Integration
public import SteinerMatchings.Saturation.Basic
public import NearTransversals.Orderings

@[expose] public section

/-! Reduction to a reading on the full point set. -/

namespace SteinerMatchings.Reading

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Sectors
open scoped Real

variable {n M : ℕ} {β : ℝ} {D T : Finset (Fin n)} {v : Vec (Fin n)} {ι : Type}

/-- Multiplication by one scaled letter for every deleted coordinate. -/
def appendLetters (D : Finset (Fin n)) (G : Vec (Fin n) → ℂ) (z : Vec (Fin n)) : ℂ :=
  G z * ∏ x ∈ D, letter z x

def ratio (D : Finset (Fin n)) : ℂ := (n.descFactorial D.card : ℂ) / (n : ℂ)^D.card

theorem ratio_le (hn : 0 < n) (D : Finset (Fin n)) : ‖ratio D‖ ≤ 1 := by
  rw [ratio, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
    div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast Nat.descFactorial_le_pow n D.card

def weight (β : ℝ) (D : Finset (Fin n)) (v : Vec (Fin n)) (s : Finset ι) (f : ι → Fin n) : ℝ :=
  ∏ x ∈ Words.singles (Words.hist s f), (β + deviation D v x)

def Transfer : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (D : Finset (Fin n)) (v : Vec (Fin n)) {ι : Type}
    (s : Finset ι) (f : ι → Fin n), s.card + D.card ≤ n →
    Localization.bracket (n - D.card) (word (n - D.card) v s f) (Laws.test D) =
      ratio D * reading (appendLetters D (word (n - D.card) v s f))

def FullBound : Prop :=
  ∀ (n M : ℕ) (β : ℝ), SmallScale n M β →
  ∀ (D : Finset (Fin n)) (v : Vec (Fin n)), energy v = 1 →
  (∀ i, Directions.amplitude v i ≤ 2) →
  ∀ {ι : Type} (s : Finset ι) (f : ι → Fin n), s.card + D.card ≤ 3 * M →
    ‖reading (appendLetters D (word (n - D.card) v s f))‖ ≤
      256^(s.card + D.card) * weight β D v s f

theorem word_bound_of (ht : Transfer) (hb : FullBound) : Sectors.WordBound := by
  intro n M β h D v hv ha ι s f hs
  rw [ht h.order D v s f (by have := h.cube; omega), norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ratio_le h.order D)).trans
    (hb n M β h D v hv ha s f hs)

end

end SteinerMatchings.Reading
