module

public import Sequential.Statement

/-!
# Statements: statistics of a uniformly random numbered one-factorization of `K_N`

`N = 2n`; the `N - 1` perfect matchings (rounds, or colours) of a uniformly random numbered one-factorization. The
notions `IsMatching` and `IsOneFactorization` are those of `Sequential/Statement.lean`.

A `def Theorem... : Prop` only states; the proofs are the theorems of the same names with a lower case initial.
-/

@[expose] public section

namespace Schedules

open Sequential Filter Finset ProbabilityTheory
open scoped Topology Nat

variable {N : ℕ}

open scoped Classical in
/-- All numbered one-factorizations of `K_N`. -/
noncomputable def factorizations (N : ℕ) : Finset (Fin (N - 1) → Equiv.Perm (Fin N)) :=
  univ.filter IsOneFactorization

open scoped Classical in
/-- The probability of an event under the uniform law on numbered one-factorizations. -/
noncomputable def prob (N : ℕ) (P : (Fin (N - 1) → Equiv.Perm (Fin N)) → Prop) : ℝ :=
  ((factorizations N).filter P).card / (factorizations N).card

/-! ## the number of bichromatic 4-cycles -/

/-- The number of 4-cycles in the union of two disjoint matchings: sets of 4 vertices stable under both. -/
def fourCycles (σ τ : Equiv.Perm (Fin N)) : ℕ :=
  ((univ.powersetCard 4).filter fun W : Finset (Fin N) => ∀ v ∈ W, σ v ∈ W ∧ τ v ∈ W).card

/-- `X`: the number of bichromatic 4-cycles of the factorization. -/
def bichromaticFourCycles (F : Fin (N - 1) → Equiv.Perm (Fin N)) : ℕ :=
  ∑ p ∈ univ.filter (fun p : Fin (N - 1) × Fin (N - 1) => p.1 < p.2), fourCycles (F p.1) (F p.2)

/-- **Limit law.** `(X - N(N-1)/8) / N` converges in distribution to the centred Gaussian of variance `1/8`
(convergence of the distribution functions at every point, the limit being continuous). -/
def TheoremNormal : Prop :=
  ∀ x : ℝ, Tendsto (fun n : ℕ => prob (2 * n) fun F =>
      ((bichromaticFourCycles F : ℝ) - (2 * n : ℕ) * ((2 * n : ℕ) - 1) / 8) / (2 * n : ℕ) ≤ x)
    atTop (𝓝 ((gaussianReal 0 (1 / 8)).real (Set.Iic x)))

/-! ## Sub-factorizations -/

/-- The colours `C` form a one-factorization of the complete graph on `W`: there are `|W| - 1` of them and each one
maps `W` to itself (the `F c`, `c ∈ C`, are then disjoint perfect matchings of `W`). -/
def IsSubfactorization (F : Fin (N - 1) → Equiv.Perm (Fin N)) (W : Finset (Fin N)) (C : Finset (Fin (N - 1))) :
    Prop :=
  C.card + 1 = W.card ∧ ∀ c ∈ C, ∀ v ∈ W, F c v ∈ W

open scoped Classical in
/-- The number of vertex sets carrying a sub-factorization of order 4. -/
noncomputable def subOfOrderFour (F : Fin (N - 1) → Equiv.Perm (Fin N)) : ℕ :=
  ((univ.powersetCard 4).filter fun W : Finset (Fin N) => ∃ C, IsSubfactorization F W C).card

/-- **Sub-factorizations, first part.** With high probability there is no proper sub-factorization of order at least 6.
(Orders 3 and 5 are impossible and order 1 is empty; `W.card` may depend on `N` in any way.) -/
def TheoremNoSubfactorization : Prop :=
  Tendsto (fun n : ℕ => prob (2 * n) fun F =>
    ∃ W C, 6 ≤ W.card ∧ W.card < 2 * n ∧ IsSubfactorization F W C) atTop (𝓝 0)

/-- **Sub-factorizations, second part.** The number of sub-factorizations of order 4 is `(1 + o(1)) N / 24` in probability. -/
def TheoremOrderFour : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ => prob (2 * n) fun F =>
    ε < |24 * (subOfOrderFour F : ℝ) / (2 * n : ℕ) - 1|) atTop (𝓝 0)

/-! ## Two rounds -/

instance instDecidableIsMatching : DecidablePred (IsMatching (N := N)) := fun σ => by unfold IsMatching; infer_instance

/-- Ordered pairs of disjoint perfect matchings. -/
def disjointPairs (N : ℕ) : Finset (Equiv.Perm (Fin N) × Equiv.Perm (Fin N)) :=
  univ.filter fun p => IsMatching p.1 ∧ IsMatching p.2 ∧ ∀ v, p.1 v ≠ p.2 v

open scoped Classical in
/-- The uniform law on pairs of disjoint perfect matchings. -/
noncomputable def disjointLaw (N : ℕ) (p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N)) : ℝ :=
  if p ∈ disjointPairs N then ((disjointPairs N).card : ℝ)⁻¹ else 0

/-- The law of the rounds `i` and `k` of a uniform factorization. -/
noncomputable def pairLaw (N : ℕ) (i k : Fin (N - 1)) (p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N)) : ℝ :=
  prob N fun F => F i = p.1 ∧ F k = p.2

/-- **Two rounds, first part.** Any two rounds are close in total variation to a uniform pair of disjoint matchings. -/
def TheoremTwoRounds : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i k : Fin (2 * n - 1), i ≠ k →
    (∑ p, |pairLaw (2 * n) i k p - disjointLaw (2 * n) p|) / ((2 : ℕ) : ℝ) ≤ ε

/-- The number of cycles of length `2l` (`l ≥ 2`) in the union of two disjoint perfect matchings: each of them splits
into two cycles of length `l` of the permutation `σ * τ`. -/
def bicolourCycles (l : ℕ) (σ τ : Equiv.Perm (Fin N)) : ℕ := (σ * τ).cycleType.count l / 2

/-- **Two rounds, second part.** The numbers of cycles of lengths `4, 6, ..., 2L` of two rounds tend to independent
Poisson variables of means `1/4, 1/6, ..., 1/(2L)`. -/
def TheoremTwoRoundsCycles : Prop :=
  ∀ (L : ℕ) (r : ℕ → ℕ), ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i k : Fin (2 * n - 1), i ≠ k →
    |prob (2 * n) (fun F => ∀ l ∈ Icc 2 L, bicolourCycles l (F i) (F k) = r l)
      - ∏ l ∈ Icc 2 L, Real.exp (-(1 / ((2 * l : ℕ) : ℝ))) * (1 / ((2 * l : ℕ) : ℝ)) ^ (r l) / (r l)!| ≤ ε

/-! ## The mean -/

/-- Mean over the uniform numbered one-factorizations of `K_N`. -/
noncomputable def EU (N : ℕ) {E : Type*} [AddCommGroup E] [Module ℝ E] (f : (Fin (N - 1) → Equiv.Perm (Fin N)) → E) : E :=
  ((factorizations N).card : ℝ)⁻¹ • ∑ F ∈ factorizations N, f F

/-- **The mean.** `E X = N(N-1)/8 + o(N)`. -/
def TheoremMean : Prop :=
  Tendsto (fun n : ℕ => (EU (2 * n) (fun F => (bichromaticFourCycles F : ℝ))
    - (2 * n : ℕ) * ((2 * n : ℕ) - 1 : ℝ) / 8) / (2 * n : ℕ)) atTop (𝓝 0)

end Schedules
