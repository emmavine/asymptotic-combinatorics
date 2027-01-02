module

public import Duplex.Gains.Sector

@[expose] public section

/-!
# Two statements used in the comparison of two laws

`PointTarget` describes the stationary points and is proved in `Points/Main`. `LocalTarget` is the localization of the coefficient near
these points and is proved in `Localize/Main`. Together with `sector_bound`, `word_main_scaled` and `layer_scaled` they give `Comparison`.
-/

namespace Duplex.Gains
open Finset NearTransversals Duplex.Words Duplex.Scales Duplex.Pairs
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ}

/-- Stationary points with amplitudes near one and value at least `1 - ζ`. `Peak t` is `Near t (30 log m / m)`. -/
def Near (t ζ : ℝ) (μ : Triple m → ℝ) (u : Vect m) (lam : ℝ) : Prop :=
  Duplex.Stationary μ u lam ∧ 1 - ζ ≤ lam ∧ ∀ i, (1 - t ^ 2) * (m : ℝ) ^ 2 ≤ (∑ a, ‖u i a‖) ^ 2

/-- Square distance after multiplication of the blocks by the phases `z`. -/
def gapSq (z : Fin 3 → ℂ) (u v : Vect m) : ℝ := (∑ i, ∑ a, ‖u i a - z i * v i a‖ ^ 2) / m

def Phases (z : Fin 3 → ℂ) : Prop := ∀ i, ‖z i‖ = 1

/-- The same class: phases of product one. -/
def Alike (u v : Vect m) : Prop := ∃ z, Phases z ∧ ∏ i, z i = 1 ∧ ∀ i a, u i a = z i * v i a

/-- One point for each class. -/
structure Net (t ζ c : ℝ) (μ : Triple m → ℝ) (S : Finset (Vect m)) (val : Vect m → ℝ) : Prop where
  near : ∀ u ∈ S, Near t ζ μ u (val u)
  card : #S ≤ m ^ 3
  cover : ∀ u lam, Near t ζ μ u lam → ∃ v ∈ S, Alike u v ∧ lam = val v
  apart : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ z, Phases z → c ≤ gapSq z u v

/-- The matrix of the pair densities. -/
def base (μ : Triple m → ℝ) : Matrix (Coord m) (Coord m) ℂ :=
  Matrix.of fun v w => if v.1 = w.1 then 0 else (((pair μ v.1 w.1 v.2 w.2 - 1) / m : ℝ) : ℂ)

/-- The deficit of the amplitudes: the sum over the blocks of one minus the square of their mean. -/
def deficit (u : Vect m) : ℝ := ∑ i, (1 - ((∑ a, ‖u i a‖) / m) ^ 2)

/-- **Stationary points.** The threshold of the values is `m ^ (-κ)`. -/
def PointTarget : Prop :=
  ∀ g κ : ℝ, 0 < g → g ≤ 1 → 0 < κ → κ ≤ 1 → ∃ c C E : ℝ, 0 < c ∧ 0 < C ∧ ∀ η : ℝ, 0 < η → 600 * η ≤ κ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (d : ℝ) (μ : Triple m → ℝ), 1 ≤ d → d ≤ m ^ᵣ η → Regular g d μ →
      (∀ u, Unit u → ‖cubic μ u‖ * ∏ i, (∑ a, ‖u i a‖) / m ≤ 1 - deficit u / 12) ∧
      (∀ u, Unit u → deficit u ≤ (g / 50) ^ 2 → ‖cubic μ u‖ ≤ 1 - g / 4 * deficit u) ∧
      (∀ u lam, Near (g / 100) (m ^ᵣ (-κ)) μ u lam → lam ≤ 1 ∧
        Axis Prod.fst (amps (scaled (point u))) (pairMatrix (table μ) (scaled (point u)) lam) (1 - g / 2) E
          (C * m ^ᵣ (2 * η - 1)) ∧
        ∑ v, drop (amps (scaled (point u))) v ≤ C * m ^ᵣ η * (m * (1 - lam)) ∧
        Pairs.energy (pairMatrix (table μ) (scaled (point u)) lam - base μ) ≤ C * m ^ᵣ η * (1 - lam)) ∧
      (∀ θ, m ^ᵣ (-κ / 2) ≤ θ → FewPhases c θ μ → ∃ S val, Net (g / 100) (m ^ᵣ (-κ)) c μ S val) ∧
      ∀ S val, Net (g / 100) (m ^ᵣ (-κ)) c μ S val → ∀ u, Unit u → deficit u ≤ (g / 100) ^ 2 →
        1 - m ^ᵣ (-κ) ≤ ‖cubic μ u‖ → ∃ v ∈ S, ∃ z, Phases z ∧ gapSq z u v ≤ C * m ^ᵣ (η - κ)

/-- **Localization**, with the cut in the total degree and `κ = 1 / 400`. -/
def LocalTarget : Prop :=
  ∀ g η : ℝ, 0 < g → g ≤ 1 → 0 < η → 10 ^ 7 * η ≤ 1 → ∀ c : ℝ, 0 < c → ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ (d : ℝ) (μ : Triple m → ℝ), 1 ≤ d → d ≤ m ^ᵣ η → Regular g d μ →
      ∀ S val, Net (g / 100) (m ^ᵣ (-(1 / 400))) c μ S val →
        ‖((m : ℂ) ^ (3 * m) * diagonals μ / (m.factorial : ℂ) ^ 2) -
          ∑ u ∈ S, pairing (partialForm (table μ) m) (sectorTotal (cutoff (1 / 400) m) (point u))‖ ≤ (m : ℝ)⁻¹

end

end Duplex.Gains
