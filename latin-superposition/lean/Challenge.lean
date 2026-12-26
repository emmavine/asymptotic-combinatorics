module

public import Mathlib

/-!
# Superposing two Latin squares at random: the statements to read

This file imports only Mathlib. The five `sorry` are intentional: these are the statements to be proved. They are proved
under the same names in the folder `Superposition/`, imported by `Solution.lean`, with the same definitions.

A Latin square of order `n` is a list of `n` permutations (its rows) such that every symbol occurs exactly once in every
column. `J` and `K` are two Latin squares; `U` and `V` are independent uniform permutations of the rows and of the
columns of `K`; `R` is the number of different pairs of symbols in the superposition of `J` and of the permuted `K`.
-/

@[expose] public section

namespace LatinSeq

/-- A Latin square of order `n`: `n` permutations (the rows) such that every symbol `s` occurs in every column `c`
exactly once. -/
def IsLatinSquare {n : ℕ} (F : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ c s : Fin n, ∃! i, F i c = s

end LatinSeq

namespace Intercalates

open Finset

variable {n : ℕ}

/-- `X`: the number of intercalates, counted by their two rows `p.1 < p.2` and their two columns `q.1 < q.2`. -/
def numIntercalates (F : Fin n → Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun x : (Fin n × Fin n) × (Fin n × Fin n) =>
    x.1.1 < x.1.2 ∧ x.2.1 < x.2.2 ∧ F x.1.1 x.2.1 = F x.1.2 x.2.2 ∧ F x.1.1 x.2.2 = F x.1.2 x.2.1).card

end Intercalates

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

/-- **The variance, with its error term**: `Var R = n² σ² + O(n)`. It implies `TheoremVariance`. -/
def VarianceRate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J K : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare J →
    LatinSeq.IsLatinSquare K → |varR J K - (n : ℝ) ^ 2 * sigma2 J K| ≤ C * n

/-- **The normal law, uniformly also in `t`**. -/
def NormalUniform : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J K : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare J →
    LatinSeq.IsLatinSquare K → ∀ t : ℝ, |cdfR J K t - (gaussianReal 0 1).real (Set.Iic t)| ≤ ε

/-- **Theorem A**: the exact mean, the variance with the error `O(n)` and the uniform normal law. -/
def TheoremA : Prop := TheoremMean ∧ VarianceRate ∧ NormalUniform

/-- Theorem A, the main statement: exact mean, variance with an error `O(n)`, uniform normal law. -/
theorem theoremA : TheoremA := by
  sorry

/-- The mean, exactly. -/
theorem theoremMean : TheoremMean := by
  sorry

/-- The variance, with an error `O(n)`. -/
theorem varianceRate : VarianceRate := by
  sorry

/-- The normal law. -/
theorem theoremNormal : TheoremNormal := by
  sorry

/-- The same with a weaker variance, `Var R / n^2 -> sigma^2`, and the normal law at each point. -/
theorem mainTheorem : MainTheorem := by
  sorry

end Superposition
