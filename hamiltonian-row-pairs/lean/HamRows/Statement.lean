module

public import Intercalates.Statement
public import Mathlib

/-!
# Statement: Hamiltonian pairs of rows in a uniformly random Latin square

This file uses Mathlib, `LatinSeq/Statement.lean` (the definition of a Latin square) and `Intercalates/Statement.lean` (`prob n` and
`mean n`: probability and expectation under the uniform law on the Latin squares of order `n`). It is the file to read.

A Latin square of order `n` is a function `F : Fin n → Equiv.Perm (Fin n)` with `LatinSeq.IsLatinSquare F`: the row `i` has the symbol
`F i c` in the column `c`. For two rows `σ`, `τ`, going from a column `c` to its symbol `τ c` and then to the column which contains this
symbol in the row `σ` is the permutation `σ⁻¹ * τ` of the columns. The two rows are a *Hamiltonian pair* if this permutation has only one
cycle: all the columns are in the same cycle.

This file only states. A `def Theorem... : Prop` is NOT a proof; the theorem is `main` in `HamRows/Assembly.lean`.
-/

@[expose] public section

namespace HamRows

open Filter Finset Intercalates
open scoped Topology ProbabilityTheory

variable {n : ℕ}

/-- The rows `σ` and `τ` form a Hamiltonian pair: all the columns are in the same cycle of `σ⁻¹ * τ`. -/
def IsHam (σ τ : Equiv.Perm (Fin n)) : Prop := ∀ c d : Fin n, (σ⁻¹ * τ).SameCycle c d

open scoped Classical in
/-- `X_{n,m}`: the number of Hamiltonian pairs among the first `m` rows. -/
noncomputable def numHamFirst (m : ℕ) (F : Fin n → Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ (p.2 : ℕ) < m ∧ IsHam (F p.1) (F p.2)).card

open scoped Classical in
/-- `X_n`: the number of Hamiltonian pairs of rows. -/
noncomputable def numHam (F : Fin n → Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ IsHam (F p.1) (F p.2)).card

open scoped Classical in
/-- The number of rows which form a Hamiltonian pair with the row `r`. -/
noncomputable def degHam (F : Fin n → Equiv.Perm (Fin n)) (r : Fin n) : ℕ :=
  (univ.filter fun s : Fin n => s ≠ r ∧ IsHam (F r) (F s)).card

/-! ## Theorem A: all the rows -/

/-- `E X_n = (e / 2) n + o(√n)`. -/
def TheoremMean : Prop :=
  Tendsto (fun n : ℕ => (mean n (fun F => (numHam F : ℝ)) - Real.exp 1 / 2 * n) / √n) atTop (𝓝 0)

/-- `Var X_n = (e / 2 + o(1)) n`. -/
def TheoremVariance : Prop :=
  Tendsto (fun n : ℕ => mean n (fun F => ((numHam F : ℝ) - mean n fun F => (numHam F : ℝ)) ^ 2) / n) atTop (𝓝 (Real.exp 1 / 2))

/-- `(X_n - (e / 2) n) / √n` converges in distribution to the centred Gaussian of variance `e / 2` (convergence of the distribution
functions at every point, the limit being continuous). -/
def TheoremNormal : Prop :=
  ∀ x : ℝ, Tendsto (fun n : ℕ => prob n fun F => ((numHam F : ℝ) - Real.exp 1 / 2 * n) / √n ≤ x) atTop
    (𝓝 ((ProbabilityTheory.gaussianReal 0 (Real.exp 1 / 2).toNNReal).real (Set.Iic x)))

/-! ## Theorem B: the first `m` rows -/

/-- `μ = e m² / (2 n)`. -/
noncomputable def muRows (m n : ℕ) : ℝ := Real.exp 1 * (m : ℝ) ^ 2 / (2 * n)

/-- **(a)** If `μ → ∞`, then `(X_{n,m} - μ) / √μ` converges in distribution to the standard Gaussian. -/
def TheoremRowsNormal : Prop :=
  ∀ m : ℕ → ℕ, (∀ n, m n ≤ n) → Tendsto (fun n => muRows (m n) n) atTop atTop →
    ∀ x : ℝ, Tendsto (fun n : ℕ => prob n fun F => ((numHamFirst (m n) F : ℝ) - muRows (m n) n) / √(muRows (m n) n) ≤ x) atTop
      (𝓝 ((ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x)))

/-- **(b)** If `μ → lam > 0`, then `X_{n,m}` converges in distribution to the Poisson law of mean `lam`. -/
def TheoremRowsPoisson : Prop :=
  ∀ m : ℕ → ℕ, (∀ n, m n ≤ n) → ∀ lam > (0 : ℝ), Tendsto (fun n => muRows (m n) n) atTop (𝓝 lam) →
    ∀ k : ℕ, Tendsto (fun n : ℕ => prob n fun F => numHamFirst (m n) F = k) atTop (𝓝 (Real.exp (-lam) * lam ^ k / k.factorial))

/-! ## Theorem C: a given row -/

/-- The number of rows which form a Hamiltonian pair with a given row converges in distribution to the Poisson law of mean `e`,
uniformly in the given row. -/
def TheoremDegree : Prop :=
  ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : Fin n,
    |prob n (fun F => degHam F r = k) - Real.exp (-Real.exp 1) * Real.exp 1 ^ k / k.factorial| ≤ ε

/-- **The main theorem**: theorems A, B and C of the article. -/
def TheoremMain : Prop :=
  (TheoremMean ∧ TheoremVariance ∧ TheoremNormal) ∧ (TheoremRowsNormal ∧ TheoremRowsPoisson) ∧ TheoremDegree

end HamRows
