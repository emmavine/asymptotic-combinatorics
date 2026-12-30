module

public import Decomp.Sector.SlowForms

@[expose] public section

/-!
# Restricting a sector to random places (Theorem 8.1 of the article): statement

The means may have a small defect, carried by a flow: hypothesis (M1).
-/

set_option linter.unusedSectionVars false

namespace Decomp.Mask

open Finset Matrix ArcMarginals Realization Realization.Witness Decomp.Sector
open Realization.Slicing hiding ind

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The radius `j₀`: it depends only on the dispersion, the gap and the size of the sector. -/
def radius (a B D : ℝ) : ℕ := ⌈2 * (2 * B + D + 6) / a⌉₊ + 1

/-- `S` and `S'` differ by at most `r` places in each ball of radius `j`. -/
def Near (Y : α → β → ℝ) (j : ℕ) (r : ℝ) (S S' : Finset (α ⊕ β)) : Prop :=
  ∀ x, (#(univ.filter fun y => y ∈ ball Y j x ∧ ¬(y ∈ S ↔ y ∈ S')) : ℝ) ≤ r

/-- **Hypotheses on the random set of active places** `act ω`, with nominal density `p₀`, for the independent variables. -/
structure MaskData (a A E ρ₁ : ℝ) (n : ℕ) (Y : α → β → ℝ) (P : FinProd) (act : P.Outcome → Finset (α ⊕ β))
    (reads : α ⊕ β → Finset P.ι) (p₀ : ℝ) : Prop where
  dep : ∀ x, P.DependsOn (fun ω => x ∈ act ω) ↑(reads x)
  poly : PolyReads E n reads
  /-- (M1), the defect of the mean is the divergence of a small flow, up to a very small error. -/
  mean : ∃ (F₀ : α → β → ℝ) (r₀ : α ⊕ β → ℝ), (∀ x, sg x * (P.expect (fun ω => ind (act ω) x) - p₀) = dv F₀ x + r₀ x) ∧
    (∀ x y, |F₀ x y| ≤ (n : ℝ) ^ (-a) * Y x y) ∧ ∀ x, |r₀ x| ≤ (n : ℝ) ^ (-A)
  /-- (M2) -/
  pair : ∀ x y, x ≠ y → (placeWalk Y x y ≠ 0 ∨ ∃ z, placeWalk Y z x ≠ 0 ∧ placeWalk Y z y ≠ 0) →
    |P.expect (fun ω => ind (act ω) x * ind (act ω) y) - p₀ ^ 2| ≤ (n : ℝ) ^ (-a / 2)
  /-- (M3) -/
  degree : ∀ x, P.prob (fun ω => (n : ℝ) ^ (-a / 4) < |∑ y, placeWalk Y x y * ind (act ω) y - p₀|) ≤ Real.exp (-(n : ℝ) ^ ρ₁)

/-- The active rows. -/
abbrev Rows (S : Finset (α ⊕ β)) : Type := {x : α // (.inl x : α ⊕ β) ∈ S}

/-- The active columns. -/
abbrev Cols (S : Finset (α ⊕ β)) : Type := {y : β // (.inr y : α ⊕ β) ∈ S}

/-- **Conclusions for a set `S` of places.** `cut Y S` is the restriction of `Y`, and the sector is close to `cut Y S / p₀`. -/
structure Restricted (a B D F : ℝ) (nn : ℕ → ℕ) (n : ℕ) (Y : α → β → ℝ) (p₀ pₛ : ℝ) (S : Finset (α ⊕ β)) : Prop where
  /-- (i) the degrees -/
  degree : ∀ x, |∑ y, placeWalk Y x y * ind S y - p₀| ≤ 2 * (n : ℝ) ^ (-a / 4)
  /-- (i) the gap, for the sum over the active places -/
  gap : ∀ f : α ⊕ β → ℝ, ∃ m : ℝ, p₀ ^ 2 / 16 * (n : ℝ) ^ (-B) * ∑ x ∈ S, (f x - m) ^ 2 ≤ En (cut Y S) f
  /-- (ii) the energy of the slow functions -/
  slow : ∀ g ∈ slowSpace (placeWalk Y) (pₛ / 4), |En (cut Y S) g - p₀ ^ 2 * En Y g| ≤ (n : ℝ) ^ (-a / 3) * En Y g
  /-- (iii) thin graphs are recognized on the slow functions of `Y` -/
  thin : ∀ (M : α → β → ℝ) (C : ℝ), (∀ x y, 0 ≤ M x y) → (∀ x y, M x y ≠ 0 → .inl x ∈ S ∧ .inr y ∈ S) → (∀ x, ∑ y, M x y ≤ C) →
    (∀ y, ∑ x, M x y ≤ C) → (∀ g ∈ slowSpace (placeWalk Y) (p₀ / 4), En M g ≤ C * p₀ * En Y g) → ∀ f, En M f ≤ 32 * C / p₀ * En (cut Y S) f
  /-- the extension of cuts -/
  extend : ∀ U ⊆ S, ∃ U' : Finset (α ⊕ β), U' ∩ S = U ∧ En Y (ind U') ≤ 160 / p₀ ^ 3 * En (cut Y S) (ind U)
  /-- (iv) the sector on the active places -/
  sector : Fintype.card (Rows S) = Fintype.card (Cols S) → ∃ Z : α → β → ℝ,
    (∀ x y, |Z x y - cut Y S x y / p₀| ≤ (n : ℝ) ^ (-a / 10) * (cut Y S x y / p₀)) ∧
      IsSector (a / 2) (B + a / 100) D (F + 1) nn n fun (x : Rows S) (y : Cols S) => Z x y

/-- **The restriction theorem.** There is an admissible family of tests, whose exponents depend only on the exponents of the data, such that
for every final law whose outcomes pass these tests, all sets near the final active set have all the properties, except with
probability `n ^ (-L)`. -/
def RestrictionTheorem : Prop :=
  ∀ a B D F A E ρ₁ : ℝ, 0 < a → a ≤ 1 / 4 → 0 ≤ B → 0 < D → 0 ≤ F → B + D + 2 * a < A → 0 ≤ E → 0 < ρ₁ →
    ∃ Et ρ₂ : ℝ, 0 ≤ Et ∧ 0 < ρ₂ ∧ ∀ e ρ L : ℝ, 0 ≤ e → 0 < ρ → 0 ≤ L → ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (Y : α → β → ℝ), IsSector a B D F nn n Y →
      ∀ p₀ pₛ : ℝ, (n : ℝ) ^ (-a / 1000) ≤ pₛ → pₛ ≤ p₀ → p₀ ≤ 1 →
      ∀ (P : FinProd) (act : P.Outcome → Finset (α ⊕ β)) (reads : α ⊕ β → Finset P.ι), MaskData a A E ρ₁ n Y P act reads p₀ →
        ∃ Te : Tests P, PolyTests Et ρ₂ n Te ∧ ∀ J, PolyLaw e ρ n P J → Passes J Te →
          finalProb J (fun ω => ¬ ∀ S, Near Y (radius a B D) ((n : ℝ) ^ (a / 10)) S (act ω) → Restricted a B D F nn n Y p₀ pₛ S)
            ≤ (n : ℝ) ^ (-L)

end

end Decomp.Mask
