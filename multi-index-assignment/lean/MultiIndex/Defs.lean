module

public import MultiIndex.LowerMain

/-!
# The upper bound: definitions

A family of partial assignments is a set `G` of assignments with, for each `σ ∈ G`, a set `T σ` of
cells of `σ`. `Good k n r γ v δ` says that in every family with at least `γ (n!)^{k-1}` members and
`#(T σ) ≤ r`, some `T σ` has cost at most `v²`, except with probability at most `δ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace MultiIndex

/-- Some member of every large family of small partial assignments is cheap. -/
def Good (k n r : ℕ) (γ v δ : ℝ) : Prop :=
  ∀ (G : Finset (Assignment k n)) (T : Assignment k n → Finset (Cell k n)),
    (∀ σ ∈ G, T σ ⊆ cells σ) → (∀ σ ∈ G, #(T σ) ≤ r) →
    γ * (n.factorial : ℝ) ^ (k - 1) ≤ #G →
    (costLaw k n).real {w | ∀ σ ∈ G, v ^ 2 < ∑ e ∈ T σ, w e} ≤ δ

/-- One term of the second-moment sum. -/
noncomputable def term (k n r : ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  (r.choose j : ℝ) * (((n - j).factorial : ℝ) / n.factorial) ^ (k - 1) * (b ^ j)⁻¹ *
    ((r.factorial : ℝ) ^ 2 * (2 * r - 2 * j).factorial /
      (((r - j).factorial : ℝ) ^ 2 * (2 * r - j).factorial))

/-- The second-moment sum `S(r, r', b)`. -/
noncomputable def Sfrag (k n r r' : ℕ) (b : ℝ) : ℝ := ∑ j ∈ Ioc r' r, term k n r b j

/-- `g(x) = 1 + (1 - x) log (1 - x) / x`. -/
noncomputable def gg (x : ℝ) : ℝ := 1 + (1 - x) * Real.log (1 - x) / x

/-- The exponent of the terms, per cell: `Φ_ρ(τ) / τ`. -/
noncomputable def Lam (k : ℕ) (ρ τ : ℝ) : ℝ :=
  1 - Real.log 2 + 2 * Real.log ρ - Real.log τ - gg (τ / ρ) - gg (τ / (2 * ρ)) + (k - 1) * gg τ

/-- The unit of length for the square roots of the costs. -/
noncomputable def scale (k n : ℕ) : ℝ := √(1 / (n:ℝ) ^ (k - 2))

/-- Asymptotic form of `Good`, for partial assignments with at most `ρ n` cells. -/
def AGood (k : ℕ) (ρ u : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∀ ε : ℝ, 0 < ε → ∀ v : ℝ, u < v →
    ∀ᶠ n : ℕ in atTop, Good k n ⌊ρ * n⌋₊ γ (v * scale k n) ε

/-! ## The steps, as propositions -/

/-- The lower bound. -/
def LowerBound : Prop := ∀ k : ℕ, 3 ≤ k → Tendsto (fun n => (costLaw k n).real
  {w | (n:ℝ) ^ (k - 2) * minCost w < Real.exp ((k:ℝ) - 2) + 1 / 4}) atTop (𝓝 0)

/-- The fragmentation lemma together with the splitting of the costs. -/
def FragStep : Prop := ∀ (k n r r' : ℕ) (b γ η v' δ' : ℝ), 2 ≤ k → r ≤ n → 0 < b → 0 < γ → 0 < η →
  η < 1 → 0 < v' → Real.exp (2 * b) / γ * Sfrag k n r r' b ≤ η ^ 4 / 4 →
  Good k n r' (γ * (1 - η)) v' δ' → Good k n r γ (√b + v') (δ' + η)

/-- The second-moment sum tends to zero below the exponent. -/
def ExponentStep : Prop := ∀ (k : ℕ) (ρ ρ' c c' : ℝ), 3 ≤ k → 0 < ρ' → ρ' < ρ → ρ ≤ 1 → 0 < c →
  c < c' → (∀ τ ∈ Set.Icc ρ' ρ, Lam k ρ τ ≤ Real.log c) →
  Tendsto (fun n : ℕ => Sfrag k n ⌊ρ * n⌋₊ ⌊ρ' * n⌋₊ (c' / (n:ℝ) ^ (k - 2))) atTop (𝓝 0)

/-- The last stages, whose number grows with `n`. -/
def TailStep : Prop := ∀ (k : ℕ) (ρ : ℝ), 3 ≤ k → 0 < ρ → (k - 1) * ρ ≤ 1 / 2 →
  AGood k ρ (15 * √ρ)

/-- The first stage: the exponent on `[ρ, 1]` is at most the larger of its end values. -/
def FirstStage : Prop := ∀ (k : ℕ) (ρ : ℝ), 3 ≤ k → 0 < ρ → ρ ≤ 1 → ∀ τ ∈ Set.Icc ρ 1,
  Lam k 1 τ ≤ max ((k:ℝ) - 2) (Lam k 1 ρ)

/-- The other stages: the exponent is decreasing. -/
def OtherStages : Prop := ∀ (k : ℕ) (ρ ρ' : ℝ), 3 ≤ k → 0 < ρ' → ρ' ≤ ρ → ρ ≤ 1 → (k - 1) * ρ ≤ 1 →
  ∀ τ ∈ Set.Icc ρ' ρ, Lam k ρ τ ≤ Lam k ρ ρ'

/-- The value of a geometric sequence of stages of ratio `q` starting at `ρ`. -/
noncomputable def geom (k : ℕ) (ρ q : ℝ) : ℝ :=
  √ρ * Real.exp ((1 - Real.log 2 - Real.log q - gg q - gg (q / 2) + (k - 1) * gg (q * ρ)) / 2) /
    (1 - √q)

/-- Numerical bounds: for each `k` a first stage, possibly one intermediate stage, and a geometric
sequence give at most `e^{k-2} + K`. -/
def Numeric (K : ℝ) : Prop := ∀ k : ℕ, 3 ≤ k → ∃ ρ₁ ρ₂ q : ℝ, 0 < ρ₂ ∧ ρ₂ < ρ₁ ∧ ρ₁ < 1 ∧
  0 < q ∧ q < 1 ∧ (k - 1) * ρ₁ ≤ 1 ∧
  (Real.exp (max ((k:ℝ) - 2) (Lam k 1 ρ₁) / 2) + Real.exp (Lam k ρ₁ ρ₂ / 2) + geom k ρ₂ q) ^ 2
    < Real.exp ((k:ℝ) - 2) + K

end MultiIndex
