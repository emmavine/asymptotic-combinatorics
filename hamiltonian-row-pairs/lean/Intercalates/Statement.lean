module

public import LatinSeq.Statement

@[expose] public section

/-!
# Statement: the number of intercalates of a uniform Latin square

This file uses Mathlib and `LatinSeq/Statement.lean` (the definition of a Latin square). It is the file to read.

A Latin square of order `n` is a function `F : Fin n → Equiv.Perm (Fin n)` with `LatinSeq.IsLatinSquare F`: the row `i`
has the symbol `F i c` in the column `c`. An intercalate is a sub-square of order 2: two rows `i < k` and two columns
`c < d` whose four cells contain two symbols only, that is `F i c = F k d` and `F i d = F k c`.

This file only states. The proofs are in `Intercalates/TheoremNormal.lean` and `Intercalates/TheoremMean.lean`.
-/

namespace Intercalates

open Filter Finset ProbabilityTheory
open scoped Topology

variable {n : ℕ}

/-- `X`: the number of intercalates, counted by their two rows `p.1 < p.2` and their two columns `q.1 < q.2`. -/
def numIntercalates (F : Fin n → Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun x : (Fin n × Fin n) × (Fin n × Fin n) =>
    x.1.1 < x.1.2 ∧ x.2.1 < x.2.2 ∧ F x.1.1 x.2.1 = F x.1.2 x.2.2 ∧ F x.1.1 x.2.2 = F x.1.2 x.2.1).card

open scoped Classical in
/-- All Latin squares of order `n`. -/
noncomputable def latinSquares (n : ℕ) : Finset (Fin n → Equiv.Perm (Fin n)) :=
  univ.filter LatinSeq.IsLatinSquare

open scoped Classical in
/-- The probability of an event under the uniform law on the Latin squares of order `n`. -/
noncomputable def prob (n : ℕ) (P : (Fin n → Equiv.Perm (Fin n)) → Prop) : ℝ :=
  ((latinSquares n).filter P).card / (latinSquares n).card

/-- The expectation of `f` under the uniform law on the Latin squares of order `n`. -/
noncomputable def mean (n : ℕ) (f : (Fin n → Equiv.Perm (Fin n)) → ℝ) : ℝ :=
  (∑ F ∈ latinSquares n, f F) / (latinSquares n).card

/-- **Theorem A, limit law.** `(X - n(n-1)/4) / n` converges in distribution to the centred Gaussian of variance `1/4`
(convergence of the distribution functions at every point, the limit being continuous). -/
def TheoremNormal : Prop :=
  ∀ x : ℝ, Tendsto (fun n : ℕ => prob n fun F =>
      ((numIntercalates F : ℝ) - (n : ℝ) * ((n : ℝ) - 1) / 4) / n ≤ x)
    atTop (𝓝 ((gaussianReal 0 (1 / 4)).real (Set.Iic x)))

/-- **Theorem A, mean.** `E X = n(n-1)/4 + o(n)`. -/
def TheoremMean : Prop :=
  Tendsto (fun n : ℕ => (mean n (fun F => (numIntercalates F : ℝ)) - (n : ℝ) * ((n : ℝ) - 1) / 4) / n) atTop (𝓝 0)

end Intercalates
