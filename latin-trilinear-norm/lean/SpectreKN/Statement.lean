module

public import DiscrepancyKN.Statement

/-!
# Statement: the centred trilinear form of a uniform one-factorization of `K_N`, `N = 2n`

This file uses Mathlib, `Sequential/Statement.lean` (`IsOneFactorization`) and `DiscrepancyKN/Statement.lean` (`prob N`,
the uniform law on the numbered one-factorizations of `K_N`). It only states: the proofs are in `SpectreKN/Main.lean`.

`F : Fin (N - 1) → Equiv.Perm (Fin N)`: in the round `i`, the vertex `v` is matched with `F i v`. Norms are written
explicitly: `norm2 x = √(∑ x_i²)`.
-/

@[expose] public section


namespace SpectreKN

open Filter Finset DiscrepancyKN
open scoped Topology

variable {N : ℕ}

/-- The Euclidean norm. -/
noncomputable def norm2 {m : ℕ} (x : Fin m → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- `∑_i x_i ∑_v y_v z_{F_i v} - (∑ x)(∑ y)(∑ z) / N`. -/
noncomputable def tri (F : Fin (N - 1) → Equiv.Perm (Fin N)) (x : Fin (N - 1) → ℝ) (y z : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ v, x i * y v * z (F i v) - (∑ i, x i) * (∑ v, y v) * (∑ w, z w) / N

/-- **The trilinear bound.** With probability `1 - o(1)`, `|Λ_F(x, y, z)| ≤ C ‖x‖ ‖y‖ ‖z‖` for all `x, y, z` at once. -/
def TheoremTrilinear : Prop :=
  ∃ C : ℝ, Tendsto (fun n : ℕ => prob (2 * n) fun F => ∀ (x : Fin (2 * n - 1) → ℝ) (y z : Fin (2 * n) → ℝ),
    |tri F x y z| ≤ C * (norm2 x * norm2 y * norm2 z)) atTop (𝓝 1)

/-- The matrix `∑_{i ∈ X} M_i` of a union of rounds applied to `y`. -/
def section_ (F : Fin (N - 1) → Equiv.Perm (Fin N)) (X : Finset (Fin (N - 1))) (y : Fin N → ℝ) : Fin N → ℝ :=
  fun v => ∑ i ∈ X, y (F i v)

/-- **Corollary.** With probability `1 - o(1)`, for every set `X` of rounds, the union of the matchings of `X` has norm at
most `C √|X|` on the vectors of sum zero. -/
def TheoremSections : Prop :=
  ∃ C : ℝ, Tendsto (fun n : ℕ => prob (2 * n) fun F => ∀ (X : Finset (Fin (2 * n - 1))) (y : Fin (2 * n) → ℝ),
    ∑ v, y v = 0 → norm2 (section_ F X y) ≤ C * Real.sqrt X.card * norm2 y) atTop (𝓝 1)

end SpectreKN
