module

public import ArcMarginals.Realization.Steps
public import ArcMarginals.Realization.System.Network

@[expose] public section

/-!
# The two ingredients of the assembly: the random network and the removal
-/

set_option linter.unusedSectionVars false

namespace Realization.System

open Finset Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The walk restricted to the free places. -/
def freeW (R : Finset (ι × ι)) (P : ι → ι → ℝ) (x y : ι) : ℝ :=
  if x ∉ exits R ∧ y ∉ entries R then P x y else 0

open Classical in
/-- **The random network**). -/
def StepNetwork : Prop :=
  ∀ (a B D cd M : ℝ) (H₀ : ℕ), 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → 0 < cd → 0 < M →
  ∃ (d : ℝ) (t : ℕ), 0 < d ∧ Even t ∧ d + 2 < a * t / 8 ∧
  ∃ k₀ cD : ℕ, ∀ k ≥ k₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (lev : ι → ZMod k) (P : ι → ι → ℝ) (Γ : SimpleGraph ι),
      SystemData a B D cd nn n lev P Γ →
      ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → ℝ) (R : Ω → Finset (ι × ι)) (A Z : Ω → Finset ι),
        (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
        (∀ x, prob q (fun ω => x ∈ touchedBy (R ω)) ≤ (n : ℝ) ^ (-M)) ∧
        ∀ ω, q ω ≠ 0 →
          Network lev (R ω) P ∧
          ((touchedBy (R ω)).card : ℝ) ≤ Fintype.card ι * (n : ℝ) ^ (-M) ∧
          (∀ x, (inBall Γ H₀ x (touchedBy (R ω))).card ≤ cD) ∧
          Access (R ω) (freeW (R ω) P) (A ω) (Z ω) n t d c C

/-- for the landmarks: removing a set of pieces with boundedly many elements in every ball of a
fixed radius, the free places carry doubly stochastic weights `(1+o(1)) P` with a gap. -/
def StepRemoval : Prop :=
  ∀ (a B D cd : ℝ), 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → 0 < cd → ∃ H₁ : ℕ,
  ∀ (k cD : ℕ), 1 ≤ k → ∀ nn : ℕ → ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (lev : ι → ZMod k) (P : ι → ι → ℝ) (Γ : SimpleGraph ι),
      SystemData a B D cd nn n lev P Γ →
      ∀ R : Finset (ι × ι), PartialWiring lev R → (∀ p ∈ R, P p.1 p.2 ≠ 0) →
        (∀ x, (inBall Γ H₁ x (touchedBy R)).card ≤ cD) →
        ∃ Ps : ι → ι → ℝ, FreeWeights lev R Ps ∧
          (∀ x y, |Ps x y - freeW R P x y| ≤ ε n * freeW R P x y) ∧
          PassGap lev R Ps ((n : ℝ) ^ (-(B + 1)))

end Realization.System
