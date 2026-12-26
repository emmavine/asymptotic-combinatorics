module

public import Intercalates.Statement
public import Mathlib.Combinatorics.Derangements.Finite

/-!
# Statement: superposition of two fixed Latin squares after random permutations

This file uses Mathlib, `LatinSeq/Statement.lean` (`IsLatinSquare`) and `Intercalates/Statement.lean`
(`numIntercalates`). It only states: the proofs are in `Superposition/Theorem.lean`.

`J` and `K` are Latin squares of order `n`: the row `x` of `J` has the symbol `J x y` in the column `y`. `U` and `V` are
independent uniform permutations of the rows and of the columns of `K`. The cell `(x, y)` shows the pair of symbols
`(J x y, K (U x) (V y))`, and `R` is the number of different pairs that appear.
-/

@[expose] public section

namespace Superposition

open Finset Equiv ProbabilityTheory

variable {n : ℕ}

/-- The number `R` of different pairs of symbols in the superposition. -/
def numPairs (J K : Fin n → Perm (Fin n)) (U V : Perm (Fin n)) : ℕ :=
  (univ.image fun p : Fin n × Fin n => (J p.1 p.2, K (U p.1) (V p.2))).card

/-- Average over the `(n!)^2` choices of `(U, V)`. -/
noncomputable def average (f : Perm (Fin n) → Perm (Fin n) → ℝ) : ℝ := (∑ U, ∑ V, f U V) / (n.factorial : ℝ) ^ 2

/-- `E R`. -/
noncomputable def meanR (J K : Fin n → Perm (Fin n)) : ℝ := average fun U V => (numPairs J K U V : ℝ)

/-- `Var R`. -/
noncomputable def varR (J K : Fin n → Perm (Fin n)) : ℝ := average fun U V => ((numPairs J K U V : ℝ) - meanR J K) ^ 2

open scoped Classical in
/-- `P((R - E R) / √(Var R) ≤ t)`. -/
noncomputable def cdfR (J K : Fin n → Perm (Fin n)) (t : ℝ) : ℝ :=
  average fun U V => if ((numPairs J K U V : ℝ) - meanR J K) / Real.sqrt (varR J K) ≤ t then 1 else 0

/-- The density of intercalates, between `0` and `1`. -/
noncomputable def rho (L : Fin n → Perm (Fin n)) : ℝ := 4 * (Intercalates.numIntercalates L : ℝ) / (n : ℝ) ^ 3

/-- The limit of `Var R / n^2`. -/
noncomputable def sigma2 (J K : Fin n → Perm (Fin n)) : ℝ :=
  Real.exp (-1) - 2 * Real.exp (-2) + rho J * rho K / 2 * Real.exp (-2)

/-- **The mean**, exactly: `E R = n² (1 - D_n / n!)`, where `D_n` is the number of derangements. -/
def TheoremMean : Prop :=
  ∀ (n : ℕ) (J K : Fin n → Perm (Fin n)), LatinSeq.IsLatinSquare J → LatinSeq.IsLatinSquare K →
    meanR J K = (n : ℝ) ^ 2 * (1 - (numDerangements n : ℝ) / n.factorial)

/-- **The variance**, uniformly in the two squares. -/
def TheoremVariance : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J K : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare J → LatinSeq.IsLatinSquare K →
    |varR J K / (n : ℝ) ^ 2 - sigma2 J K| ≤ ε

/-- **The normal law**, uniformly in the two squares. -/
def TheoremNormal : Prop :=
  ∀ t : ℝ, ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J K : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare J →
    LatinSeq.IsLatinSquare K → |cdfR J K t - (gaussianReal 0 1).real (Set.Iic t)| ≤ ε

/-- The three statements together. -/
def MainTheorem : Prop := TheoremMean ∧ TheoremVariance ∧ TheoremNormal

end Superposition
