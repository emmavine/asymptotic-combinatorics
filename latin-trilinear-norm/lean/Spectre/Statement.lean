module

public import Intercalates.Statement

/-!
# Statement: the centred trilinear form of a uniform Latin square

This file uses Mathlib, `LatinSeq/Statement.lean` (the definition of a Latin square) and `Intercalates/Statement.lean`
(`prob n`, the uniform law on the Latin squares of order `n`). It only states: the proofs are in `Spectre/Theorem.lean`.

A Latin square of order `n` is `F : Fin n → Equiv.Perm (Fin n)` with `LatinSeq.IsLatinSquare F`: the row `r` has the
symbol `F r c` in the column `c`. Norms are written explicitly: `norm2 x = √(∑ x_i²)`.
-/

@[expose] public section


namespace Spectre

open Filter Finset
open scoped Topology

variable {n : ℕ}

/-- The Euclidean norm. -/
noncomputable def norm2 (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- `∑_{(r,c,s) ∈ L} x_r y_c z_s - (∑ x)(∑ y)(∑ z) / n`. -/
noncomputable def tri (F : Fin n → Equiv.Perm (Fin n)) (x y z : Fin n → ℝ) : ℝ :=
  ∑ r, ∑ c, x r * y c * z (F r c) - (∑ r, x r) * (∑ c, y c) * (∑ s, z s) / n

/-- **The trilinear bound.** With probability `1 - o(1)`, `|Λ_L(x, y, z)| ≤ C ‖x‖ ‖y‖ ‖z‖` for all `x, y, z` at once. -/
def TheoremTrilinear : Prop :=
  ∃ C : ℝ, Tendsto (fun n : ℕ => Intercalates.prob n fun F => ∀ x y z : Fin n → ℝ,
    |tri F x y z| ≤ C * (norm2 x * norm2 y * norm2 z)) atTop (𝓝 1)

/-- The matrix `∑_{r ∈ X} M_r` (columns by symbols) applied to `y`. -/
def section_ (F : Fin n → Equiv.Perm (Fin n)) (X : Finset (Fin n)) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun c => ∑ r ∈ X, y (F r c)

/-- **Unions of rows** (upper bound). With probability `1 - o(1)`, for every set `X` of rows, the matrix `∑_{r ∈ X} M_r` has
norm at most `C √|X|` on the vectors of sum zero. -/
def TheoremSections : Prop :=
  ∃ C : ℝ, Tendsto (fun n : ℕ => Intercalates.prob n fun F => ∀ (X : Finset (Fin n)) (y : Fin n → ℝ), ∑ s, y s = 0 →
    norm2 (section_ F X y) ≤ C * Real.sqrt X.card * norm2 y) atTop (𝓝 1)

end Spectre
