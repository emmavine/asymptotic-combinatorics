module

public import Mathlib

@[expose] public section

/-!
# Intercalates in random Latin squares: the statements to read

This file imports only Mathlib. The eleven `sorry` are intentional: these are the statements to be proved. They are proved
under the same names in the modules imported by `Solution.lean`, with the same definitions (`LatinSeq/Statement.lean`,
`Intercalates/Statement.lean`, `Intercalates/Statement2.lean`, `Variance/Statement.lean`,
`Variance/Rate/Steps.lean`).

A Latin square of order `n` is a list `F` of `n` permutations of `Fin n`, the rows: the row `i` has the symbol `F i c` in
the column `c`, and every symbol occurs exactly once in every column.

* `LatinSeq`: the law of the first `t` rows of a uniformly random Latin square (`uniformLaw`) is compared with the law
  `seqLaw` of the array obtained by choosing one row at a time, uniformly among the permutations which agree nowhere with
  the previous rows, in relative entropy (`relEnt`) and in total variation (`tvDist`). `blockSize n = ⌊n^(1/200)⌋`.
* `Intercalates`: the number of intercalates (sub-squares of order 2) of a uniformly random Latin square, its limit law
  and its mean; the law of the first few rows; subsquares of order at least 4.
* `Variance`: the variance of the number of intercalates; `Variance.Rate.EntropyRate`, a polynomial rate for the relative
  entropy.

Origin. The statement in total variation is not new: Mira, *Counting and exact uniform generation of labeled Latin
squares*, preprint hexagon:2612.02237v1, Corollary 5.3, announces it, and for more rows (all but the last `h` rows,
`h → ∞`). We have not found there that the relative entropy tends to zero. Several steps of the proof are taken from
the same preprint; see `README.md`. `TheoremSubsquares` is a theorem of Allsop and Wanless,
arXiv:2409.08446, who prove more.
-/

namespace LatinSeq

open Filter Finset
open scoped Topology

/-- `t` rows, two of which never agree: a `t × n` Latin rectangle. -/
def IsRectangle {n t : ℕ} (σ : Fin t → Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, i ≠ j → ∀ c, σ i c ≠ σ j c

/-- A Latin square of order `n`: `n` permutations (the rows) such that every symbol `s` occurs in every column `c`
exactly once. -/
def IsLatinSquare {n : ℕ} (F : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ c s : Fin n, ∃! i, F i c = s

/-- The number of Latin squares of order `n`. -/
noncomputable def numLatin (n : ℕ) : ℕ := Nat.card {F : Fin n → Equiv.Perm (Fin n) // IsLatinSquare F}

/-- The law of the first `t` rows of a uniformly random Latin square (for `t ≤ n`). -/
noncomputable def uniformLaw (n t : ℕ) (σ : Fin t → Equiv.Perm (Fin n)) : ℝ :=
  (Nat.card {F : Fin n → Equiv.Perm (Fin n) //
      IsLatinSquare F ∧ ∀ i : Fin t, ∃ j : Fin n, (j : ℕ) = i ∧ F j = σ i} : ℝ) / numLatin n

/-- The number of permutations which agree nowhere with the rows before row `i`. -/
noncomputable def available {n t : ℕ} (σ : Fin t → Equiv.Perm (Fin n)) (i : Fin t) : ℕ :=
  Nat.card {τ : Equiv.Perm (Fin n) // ∀ j < i, ∀ c, τ c ≠ σ j c}

open scoped Classical in
/-- The probability that the row by row construction produces the rows `σ`. -/
noncomputable def seqLaw (n t : ℕ) (σ : Fin t → Equiv.Perm (Fin n)) : ℝ :=
  if IsRectangle σ then ∏ i, (available σ i : ℝ)⁻¹ else 0

/-- Total variation distance between the two laws of the first `t` rows. -/
noncomputable def tvDist (n t : ℕ) : ℝ :=
  (1 / 2) * ∑ σ : Fin t → Equiv.Perm (Fin n), |uniformLaw n t σ - seqLaw n t σ|

/-- Relative entropy of the uniform law of the first `t` rows with respect to the sequential one. -/
noncomputable def relEnt (n t : ℕ) : ℝ :=
  ∑ σ : Fin t → Equiv.Perm (Fin n), uniformLaw n t σ * Real.log (uniformLaw n t σ / seqLaw n t σ)

/-- `b = ⌊n^(1/200)⌋`. -/
noncomputable def blockSize (n : ℕ) : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / 200)⌋₊

/-- Relative entropy: all but the last `h` rows, for every `h ≥ b`. -/
def TheoremEntropy : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, t + blockSize n ≤ n → relEnt n t ≤ ε

/-- Relative entropy: the first `κ n` rows, `κ < 1` fixed. -/
def TheoremEntropyLinear : Prop :=
  ∀ κ < (1 : ℝ), ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, (t : ℝ) ≤ κ * n → relEnt n t ≤ ε

/-- Total variation: all but the last `h` rows, for every `h ≥ b`. -/
def TheoremTV : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, t + blockSize n ≤ n → tvDist n t ≤ ε

/-- Total variation: the first `κ n` rows, `κ < 1` fixed. -/
def TheoremTVLinear : Prop :=
  ∀ κ < (1 : ℝ), ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, (t : ℝ) ≤ κ * n → tvDist n t ≤ ε

end LatinSeq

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

namespace Intercalates

open Filter Finset
open scoped Topology

/-- The number of `k × n` Latin rectangles. -/
noncomputable def numRectangles (n k : ℕ) : ℕ :=
  Nat.card {σ : Fin k → Equiv.Perm (Fin n) // LatinSeq.IsRectangle σ}

open scoped Classical in
/-- The uniform law on the `k × n` Latin rectangles. -/
noncomputable def rectangleLaw (n k : ℕ) (σ : Fin k → Equiv.Perm (Fin n)) : ℝ :=
  if LatinSeq.IsRectangle σ then (numRectangles n k : ℝ)⁻¹ else 0

/-- Total variation distance between the law of the first `k` rows of a uniform Latin square and the uniform law on the
`k × n` Latin rectangles. -/
noncomputable def rowsDist (n k : ℕ) : ℝ :=
  (1 / 2) * ∑ σ : Fin k → Equiv.Perm (Fin n), |LatinSeq.uniformLaw n k σ - rectangleLaw n k σ|

/-- **Theorem B(b).** Few rows of a random Latin square are almost a random Latin rectangle. -/
def TheoremRows : Prop :=
  ∀ k : ℕ → ℕ, Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
    Tendsto (fun n : ℕ => rowsDist n (k n)) atTop (𝓝 0)

/-- A subsquare of order `m`: `m` rows, `m` columns and `m` symbols, the cells of these rows and columns containing only
these symbols. It is proper if `m < n`. -/
def HasSubsquare {n : ℕ} (F : Fin n → Equiv.Perm (Fin n)) (m : ℕ) : Prop :=
  ∃ R C S : Finset (Fin n), R.card = m ∧ C.card = m ∧ S.card = m ∧ ∀ i ∈ R, ∀ c ∈ C, F i c ∈ S

/-- **Theorem C (Allsop and Wanless).** -/
def TheoremSubsquares : Prop :=
  Tendsto (fun n : ℕ => prob n fun F => ∃ m, 4 ≤ m ∧ m < n ∧ HasSubsquare F m) atTop (𝓝 0)

end Intercalates

namespace Variance

open Filter Intercalates
open scoped Topology

/-- The variance of the number of intercalates of a uniformly random Latin square of order `n`. -/
noncomputable def variance (n : ℕ) : ℝ :=
  mean n (fun F => ((numIntercalates F : ℝ) - mean n fun F => (numIntercalates F : ℝ)) ^ 2)

/-- `Var X = (1/4 + o(1)) n²`. -/
def TheoremVariance : Prop := Tendsto (fun n : ℕ => variance n / (n : ℝ) ^ 2) atTop (𝓝 (1 / 4))

/-- `E ((X - n(n-1)/4) / n)² → 1/4`. -/
def TheoremSecondMoment : Prop :=
  Tendsto (fun n : ℕ => mean n fun F => (((numIntercalates F : ℝ) - (n : ℝ) * ((n : ℝ) - 1) / 4) / n) ^ 2)
    atTop (𝓝 (1 / 4))

end Variance

namespace Variance.Rate

open LatinSeq

/-- **The rate**: the relative entropy of the first `t ≤ n - b` rows is `O(n^(-c))`. -/
def EntropyRate : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, t + blockSize n ≤ n → relEnt n t ≤ C * (n : ℝ) ^ (-c)

end Variance.Rate

/-! ## The theorems of `LatinSeq` -/

namespace LatinSeq

/-- All but the last `h` rows, `h ≥ ⌊n^(1/200)⌋`: the relative entropy tends to zero. -/
theorem theoremEntropy : TheoremEntropy := by
  sorry

/-- The same for the first `κ n` rows, `κ < 1`. -/
theorem theoremEntropyLinear : TheoremEntropyLinear := by
  sorry

/-- All but the last `h` rows, `h ≥ ⌊n^(1/200)⌋`: the total variation distance tends to zero. -/
theorem theoremTV : TheoremTV := by
  sorry

/-- The same for the first `κ n` rows, `κ < 1`. -/
theorem theoremTVLinear : TheoremTVLinear := by
  sorry

end LatinSeq

/-! ## The theorems of `Intercalates` -/

namespace Intercalates

/-- The limit law of the number of intercalates. -/
theorem theoremNormal : TheoremNormal := by
  sorry

/-- The mean number of intercalates. -/
theorem theoremMean : TheoremMean := by
  sorry

end Intercalates

/-! ## The theorems of `Intercalates.Extra` -/

namespace Intercalates.Extra

/-- Few rows of a random Latin square. -/
theorem theoremRows : TheoremRows := by
  sorry

/-- No proper subsquare of order at least 4 (a theorem of Allsop and Wanless). -/
theorem theoremSubsquares : TheoremSubsquares := by
  sorry

end Intercalates.Extra

/-! ## The theorems of `Variance` -/

namespace Variance

/-- `E ((X - n(n-1)/4) / n)²` tends to `1/4`. -/
theorem theoremSecondMoment : TheoremSecondMoment := by
  sorry

/-- The variance of the number of intercalates is `(1/4 + o(1)) n²`. -/
theorem theoremVariance : TheoremVariance := by
  sorry

end Variance

namespace Variance.Rate

/-- All but the last `h` rows, `h ≥ ⌊n^(1/200)⌋`: the relative entropy is `O(n^(-c))` for some constant `c > 0`. -/
theorem entropyRate : EntropyRate := by
  sorry

end Variance.Rate
