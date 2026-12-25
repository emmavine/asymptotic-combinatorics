module

public import BoundedDegree.Hypotheses

@[expose] public section

/-!
# Decomposition of the local estimate (Theorem 3.2 of the article)

`LocalSteps` states what sections 6 to 9 have to provide, for one choice of the data:

* `S` — the removed set; `CleaningStep` provides `Clean` (21) and the value of `L` when there is no failure.
* `Dev` — the deviation of the normalised pattern counts (§ 6, Corollary II.10);
* `fail`, `S`, `L` — the cleaning of § 6 (Proposition XV): failure, non-empty removed set, cost `L_S`;
* `patterns` — exponential moments of `Dev` (switchings);
* `cleaning` — the probability of failure and the exponential moment of `L`;
* `central` — no vertex removed: `|log X| ≤ Y` (§ 7 zero-free disc, § 8 coefficients, § 9 the two zones);
* `boundary` — some vertex removed: `X ≤ exp(Y + L/(2λ))` (§ 9, reinsertion of the boundary),

where `Y = C_Y (Dev + j^(-3/2))` and `λ = j^(1+e)`. The crude bound for every graph (step (v) of § 9.3) is proved in
`Crude.lean`. `Assembly.lean` proves `LocalSteps → LocalEstimate`; the four properties are proved in other files.
-/

namespace BoundedDegree.Local

open Finset BoundedDegree
open scoped Classical

noncomputable section

/-- The objects built by sections 6 to 8, for `N` vertices, degree `j` and demand `a`. -/
structure Data where
  Dev : (N j a : ℕ) → SimpleGraph (Fin N) → ℝ
  fail : (N j : ℕ) → SimpleGraph (Fin N) → Prop
  /-- The set of vertices removed by the cleaning. -/
  S : (N j : ℕ) → SimpleGraph (Fin N) → Finset (Fin N)
  L : (N j : ℕ) → SimpleGraph (Fin N) → ℝ

/-- Some vertex was removed. -/
def Data.removed (D : Data) (N j : ℕ) (G : SimpleGraph (Fin N)) : Prop := (D.S N j G).Nonempty

/-- The number of neighbours of `v` in `S`. -/
noncomputable def rdeg {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (v : Fin N) : ℕ :=
  (S.filter fun w => w ∈ G.neighborSet v).card

/-- `L_S = n_S j^(1-6ρ) + R`, `R` the sum of the `r_v ≥ j^(1-12ρ)` over the kept vertices. -/
noncomputable def Ls {N : ℕ} (j : ℕ) (ρ : ℝ) (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) : ℝ :=
  S.card * (j : ℝ) ^ (1 - 6 * ρ)
    + ∑ v ∈ Sᶜ.filter (fun v => (j : ℝ) ^ (1 - 12 * ρ) ≤ rdeg G S v), (rdeg G S v : ℝ)

/-- `‖B_C‖ ≤ j^(-ρ)` for `B = A/j - 11ᵀ/N`, as a bound of the bilinear form. -/
def SmallNorm {N : ℕ} (j : ℕ) (ρ : ℝ) (G : SimpleGraph (Fin N)) (C : Finset (Fin N)) : Prop :=
  ∀ x y : Fin N → ℝ,
    |∑ u ∈ C, ∑ v ∈ C, x u * (G.adjMatrix ℝ u v / j - 1 / N) * y v|
      ≤ (j : ℝ) ^ (-ρ) * Real.sqrt (∑ u ∈ C, x u ^ 2) * Real.sqrt (∑ v ∈ C, y v ^ 2)

/-- The properties (21) of the kept set `C = Sᶜ`. -/
structure Clean {N : ℕ} (j : ℕ) (ρ : ℝ) (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) : Prop where
  card : (S.card : ℝ) ≤ N * (j : ℝ) ^ (-(60 * ρ))
  norm : SmallNorm j ρ G Sᶜ
  deg : ∀ v ∉ S, (rdeg G S v : ℝ) ≤ (j : ℝ) ^ (1 - 6 * ρ)

def Yv (D : Data) (CY : ℝ) (N j a : ℕ) (G : SimpleGraph (Fin N)) : ℝ := CY * (D.Dev N j a G + (j : ℝ) ^ (-(3 / 2 : ℝ)))

/-- The ranges of the theorem. -/
def Range (Δ N j a : ℕ) : Prop := bN N ≤ j ∧ j ≤ N - 1 ∧ 1 ≤ a ∧ a ≤ Δ ∧ Even (N * j) ∧ Even (N * a)

/-- Corollary II.10. -/
def PatternStep (D : Data) (Δ : ℕ) (ω : ℝ) : Prop :=
  ∀ Γ > (0 : ℝ), ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀, ∀ j a, Range Δ N j a →
    (∀ G ∈ regs N j, 0 ≤ D.Dev N j a G) ∧
    avg (regs N j) (fun G => Real.exp (Γ * (j : ℝ) ^ (1 + ω) * D.Dev N j a G)) ≤ C

/-- Proposition XV. -/
def CleaningStep (D : Data) (ρ : ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j, bN N ≤ j → j ≤ N - 1 → Even (N * j) →
    (∀ G ∈ regs N j, 0 ≤ D.L N j G) ∧
  (∀ G ∈ regs N j, ¬D.fail N j G → Clean j ρ G (D.S N j G) ∧ D.L N j G = Ls j ρ G (D.S N j G)) ∧
    avg (regs N j) (fun G => if D.fail N j G then 1 else 0) ≤ Real.exp (-((N : ℝ) * (j : ℝ) ^ (1 - 70 * ρ))) ∧
    avg (regs N j) (fun G => if ¬D.fail N j G ∧ D.removed N j G then Real.exp (D.L N j G) else 0) ≤
      Real.exp (-((j : ℝ) ^ (1 - 7 * ρ)))

/-- No vertex removed: `|log X| ≤ Y`. -/
def CentralStep (D : Data) (Δ : ℕ) (CY : ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a, Range Δ N j a → ∀ G ∈ regs N j, ¬D.fail N j G → ¬D.removed N j G →
    0 < Xv j a G ∧ |Real.log (Xv j a G)| ≤ Yv D CY N j a G

/-- Some vertex removed: `X ≤ exp(Y + L/(2λ))`. -/
def BoundaryStep (D : Data) (Δ : ℕ) (CY e : ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a, Range Δ N j a → ∀ G ∈ regs N j, ¬D.fail N j G → D.removed N j G →
    Xv j a G ≤ Real.exp (Yv D CY N j a G + D.L N j G / (2 * lam e j))

/-- What sections 6 to 9 have to provide. -/
def LocalSteps : Prop :=
  ∀ Δ : ℕ, ∃ (D : Data) (ρ ω e CY : ℝ), 0 < ρ ∧ 0 < e ∧ e < ω ∧ ω < 1 / 2 ∧ e + 70 * ρ < 1 ∧ 7 * ρ < 1 ∧ 0 < CY ∧
    PatternStep D Δ ω ∧ CleaningStep D ρ ∧ CentralStep D Δ CY ∧ BoundaryStep D Δ CY e

end

end BoundedDegree.Local
