module

public import RuskeySavage.Statements.CircuitsAndSquares

@[expose] public section

/-!
# Statement of the circuit theorem
-/

set_option linter.unusedSectionVars false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

open Classical in
/-- **The circuit theorem** (statement). -/
def StepCircuitsFixed : Prop :=
  ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧ ∀ a B : ℝ, 0 < a → 1 ≤ B → ∃ C₁ : ℝ, ∀ c₀ e : ℝ, 1 ≤ c₀ → 1 ≤ e →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ρ χ : Type) (_ : Fintype ρ) (_ : Fintype χ) (_ : DecidableEq ρ) (_ : DecidableEq χ)
      (pr : ρ → V n) (pc : χ → V n) (W : ρ → χ → ℝ),
      2 ≤ Fintype.card ρ → Fintype.card ρ ≤ 2 ^ (2 * n) →
      (∀ u, ∑ v, W u v = 1) → (∀ v, ∑ u, W u v = 1) →
      (∀ u v, 0 ≤ W u v ∧ W u v ≤ (n : ℝ) ^ (-a)) →
      (∀ g : ρ → ℝ, ∀ g' : χ → ℝ, ∃ m : ℝ, (n : ℝ) ^ (-B) *
        (∑ u, (g u - m) ^ 2 + ∑ v, (g' v - m) ^ 2) ≤ ∑ u, ∑ v, W u v * (g u - g' v) ^ 2) →
      (∀ u v, W u v ≠ 0 → (Q n).Adj (pr u) (pc v)) →
      (∀ x, ((univ.filter fun u => pr u = x).card : ℝ) ≤ c₀) →
      (∀ x, ((univ.filter fun v => pc v = x).card : ℝ) ≤ c₀) →
      ∃ (μ : (ρ ≃ χ) → ℝ) (K : (ρ ≃ χ) → Circuit ρ → ℝ) (Us : Circuit ρ → Finset ρ)
        (near : ρ → Finset ρ),
        (∀ h, 0 < μ h) ∧ (∀ h c, 0 ≤ K h c) ∧
        (∀ h c, K h c ≠ 0 → c.rows.card = 1 ∨
          (⌈(n : ℝ) ^ (B + 4)⌉₊ ≤ c.rows.card ∧ c.rows.card ≤ 2 * ⌈(n : ℝ) ^ (B + 4)⌉₊)) ∧
        (∀ h c, K h c ≠ 0 → ∀ u ∈ c.rows, W u (h (c.σ u)) ≠ 0) ∧
        -- (i)
        (∀ h c, (∀ u, W u (h u) ≠ 0) → μ h * K h c = μ (c.act h) * K (c.act h) c.rev) ∧
        (∀ c, Us c.rev = Us c ∧ ((Us c).card : ℝ) ≤ (n : ℝ) ^ C₁) ∧
        -- required only for the loops and the circuits of admissible length
        (∀ c : Circuit ρ, (c.rows.card = 1 ∨
          (⌈(n : ℝ) ^ (B + 4)⌉₊ ≤ c.rows.card ∧ c.rows.card ≤ 2 * ⌈(n : ℝ) ^ (B + 4)⌉₊)) →
          c.rows ⊆ Us c) ∧
        (∀ h h' c, (∀ u, W u (h u) ≠ 0) → (∀ u, W u (h' u) ≠ 0) → (∀ u ∈ Us c, h u = h' u) →
          K h c = K h' c) ∧
        (∀ x, ((near x).card : ℝ) ≤ (n : ℝ) ^ C₁ ∧
          ∀ c, x ∈ Us c → ∃ u ∈ near x, u ∈ c.rows) ∧
        ∀ h, (∀ u, W u (h u) ≠ 0) → ∃ (_ : Fintype (Circuit ρ)),
          -- (ii)
          (∀ u, ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows), K h c ≤ C₂) ∧
          (∀ u v, ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = v), K h c ≤
            C₂ * W u (h v)) ∧
          -- (iii)
          ∀ S : Finset ρ, (S.card : ℝ) ≤ (n : ℝ) ^ e → ∃ Ex : Finset ρ,
            (Ex.card : ℝ) ≤ ε n * S.card ∧
            (∀ u, u ∉ Ex → ∀ r, r ∉ Ex → c * W u (h r) ≤
              ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = r ∧
                ∀ v ∈ c.rows, v ∈ S → v = u ∨ v = r), K h c) ∧
            ∀ u, u ∉ Ex → ∑ v ∈ S ∪ Ex, W u (h v) ≤ 1 / 2

end Combined
