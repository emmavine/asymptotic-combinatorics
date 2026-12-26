module

public import Mathlib

/-!
# Statistics of a uniformly random one-factorization of the complete graph: the statements to read

This file imports only Mathlib. The thirteen `sorry` are intentional: these are the statements to be proved. They are
proved under the same names in `Sequential/Main.lean` and in `Schedules/`, imported by `Solution.lean`, with the same
definitions (`Sequential/Statement.lean`, `Schedules/Statement.lean` and `Statement2.lean`).

`N = 2n`, `d = N - 1`. A numbered one-factorization of `K_N` is a list of `d` perfect matchings (the rounds) which cover
every edge once.

* Namespace `Sequential`: the first rounds of a uniform numbered one-factorization are close to the sequential random
  construction (Theorem 1.1 of the article). `tvDist` does not count the probability that the construction fails;
  `TheoremSurvival` says that it tends to zero.
* Namespace `Schedules`: theorems of the article on the number of bichromatic 4-cycles, the sub-factorizations, two
  rounds, and unions of a fixed number of rounds (the last ones as edge expansion, not as bounds on eigenvalues).
-/

@[expose] public section

namespace Sequential

open Filter Finset
open scoped Topology

/-- A perfect matching of the complete graph, as the involution which exchanges the two ends of every edge. -/
def IsMatching {N : ℕ} (σ : Equiv.Perm (Fin N)) : Prop := (∀ v, σ v ≠ v) ∧ ∀ v, σ (σ v) = v

/-- `t` pairwise disjoint perfect matchings, in order. -/
def IsSchedule {N t : ℕ} (σ : Fin t → Equiv.Perm (Fin N)) : Prop :=
  (∀ i, IsMatching (σ i)) ∧ ∀ i j, i ≠ j → ∀ v, σ i v ≠ σ j v

/-- A numbered one-factorization of `K_N`: `N - 1` perfect matchings such that every pair of distinct vertices is matched
by exactly one of them. -/
def IsOneFactorization {N : ℕ} (F : Fin (N - 1) → Equiv.Perm (Fin N)) : Prop :=
  (∀ i, IsMatching (F i)) ∧ ∀ u v : Fin N, u ≠ v → ∃! i, F i u = v

/-- The law of the first `t` rounds of a uniformly random numbered one-factorization (for `t ≤ N - 1`). -/
noncomputable def uniformLaw (N t : ℕ) (σ : Fin t → Equiv.Perm (Fin N)) : ℝ :=
  (Nat.card {F : Fin (N - 1) → Equiv.Perm (Fin N) //
      IsOneFactorization F ∧ ∀ i : Fin t, ∃ j : Fin (N - 1), (j : ℕ) = i ∧ F j = σ i} : ℝ) /
    Nat.card {F : Fin (N - 1) → Equiv.Perm (Fin N) // IsOneFactorization F}

/-- The number of perfect matchings disjoint from the rounds before round `i`. -/
noncomputable def available {N t : ℕ} (σ : Fin t → Equiv.Perm (Fin N)) (i : Fin t) : ℕ :=
  Nat.card {τ : Equiv.Perm (Fin N) // IsMatching τ ∧ ∀ j < i, ∀ v, τ v ≠ σ j v}

open scoped Classical in
/-- The probability that the sequential construction produces the rounds `σ`. -/
noncomputable def seqLaw (N t : ℕ) (σ : Fin t → Equiv.Perm (Fin N)) : ℝ :=
  if IsSchedule σ then ∏ i, (available σ i : ℝ)⁻¹ else 0

/-- Total variation distance between the two laws of the first `t` rounds. -/
noncomputable def tvDist (N t : ℕ) : ℝ :=
  (1 / 2) * ∑ σ : Fin t → Equiv.Perm (Fin N), |uniformLaw N t σ - seqLaw N t σ|

/-- Relative entropy of the uniform law of the first `t` rounds with respect to the sequential one. -/
noncomputable def relEnt (N t : ℕ) : ℝ :=
  ∑ σ : Fin t → Equiv.Perm (Fin N), uniformLaw N t σ * Real.log (uniformLaw N t σ / seqLaw N t σ)

/-- `b = ⌊N^(1/200)⌋`. -/
noncomputable def blockSize (N : ℕ) : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 200)⌋₊

/-- The relative entropy of the first `d - b` rounds tends to zero. -/
def TheoremEntropy : Prop :=
  Tendsto (fun n => relEnt (2 * n) (2 * n - 1 - blockSize (2 * n))) atTop (𝓝 0)

/-- Total variation: all but the last `h` rounds, for every `h ≥ b`. -/
def TheoremTV : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, t + blockSize (2 * n) ≤ 2 * n - 1 → tvDist (2 * n) t ≤ ε

/-- Total variation: the first `κ N` rounds, `κ < 1` fixed. -/
def TheoremTVLinear : Prop :=
  ∀ κ < (1 : ℝ), ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, (t : ℝ) ≤ κ * (2 * n : ℕ) → tvDist (2 * n) t ≤ ε

/-- The sequential construction survives these rounds with probability `1 - o(1)`. -/
def TheoremSurvival : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, t + blockSize (2 * n) ≤ 2 * n - 1 →
    1 - ε ≤ ∑ σ : Fin t → Equiv.Perm (Fin (2 * n)), seqLaw (2 * n) t σ

/-- The relative entropy of the first `d - b` rounds tends to zero. -/
theorem theoremEntropy : TheoremEntropy := by
  sorry

/-- Total variation, all but the last `h >= b` rounds. -/
theorem theoremTV : TheoremTV := by
  sorry

/-- Total variation, the first `kappa N` rounds, `kappa < 1`. -/
theorem theoremTVLinear : TheoremTVLinear := by
  sorry

/-- The sequential construction survives these rounds. -/
theorem theoremSurvival : TheoremSurvival := by
  sorry

end Sequential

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

namespace Schedules

open Sequential Filter Finset
open scoped Topology

variable {N : ℕ}

/-- The union of the colours of `D`: `u` and `v` are joined when one of these rounds matches them. -/
def unionGraph (F : Fin (N - 1) → Equiv.Perm (Fin N)) (D : Finset (Fin (N - 1))) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun u v => ∃ c ∈ D, F c u = v

open scoped Classical in
/-- Every set `S` of at most half of the vertices has at least `h |S|` edges to its complement. -/
def IsEdgeExpander (G : SimpleGraph (Fin N)) (h : ℝ) : Prop :=
  ∀ S : Finset (Fin N), S.Nonempty → 2 * S.card ≤ N → h * S.card ≤ (G.interedges S Sᶜ).card

/-- **`r ≥ 4`.** With high probability the union of ANY `r` colours is an edge expander. -/
def TheoremUnionsExpand : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ h : ℝ, 0 < h ∧
    Tendsto (fun n : ℕ => prob (2 * n) fun F =>
      ∀ D : Finset (Fin (2 * n - 1)), D.card = r → IsEdgeExpander (unionGraph F D) h) atTop (𝓝 1)

/-- **`r = 3`.** With high probability some three colours have a disconnected union. -/
def TheoremUnionsThree : Prop :=
  Tendsto (fun n : ℕ => prob (2 * n) fun F =>
    ∃ D : Finset (Fin (2 * n - 1)), D.card = 3 ∧ ¬(unionGraph F D).Connected) atTop (𝓝 1)

/-- **Existence.** For `r ≥ 4` and all large even `N` there is a one-factorization of `K_N` all of whose unions of
`r` colours are expanders, with a constant which does not depend on `N`. -/
def TheoremUnionsExist : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ h : ℝ, 0 < h ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ F : Fin (2 * n - 1) → Equiv.Perm (Fin (2 * n)), IsOneFactorization F ∧
      ∀ D : Finset (Fin (2 * n - 1)), D.card = r → IsEdgeExpander (unionGraph F D) h

/-- Theorem A: limit law of the number of bichromatic 4-cycles. -/
theorem theoremNormal : TheoremNormal := by
  sorry

/-- Theorem A: the mean. -/
theorem theoremMean : TheoremMean := by
  sorry

/-- Theorem B: no proper sub-factorization of order at least 6. -/
theorem theoremNoSubfactorization : TheoremNoSubfactorization := by
  sorry

/-- Theorem B: number of sub-factorizations of order 4. -/
theorem theoremOrderFour : TheoremOrderFour := by
  sorry

/-- Theorem C (a), as edge expansion. -/
theorem theoremUnionsExpand : TheoremUnionsExpand := by
  sorry

/-- Theorem C: some three rounds have a disconnected union. -/
theorem theoremUnionsThree : TheoremUnionsThree := by
  sorry

/-- Existence for `r >= 4`, as edge expansion. -/
theorem theoremUnionsExist : TheoremUnionsExist := by
  sorry

/-- Theorem D (a): the law of two rounds. -/
theorem theoremTwoRounds : TheoremTwoRounds := by
  sorry

/-- Theorem D (b): Poisson limits of the cycles of two rounds. -/
theorem theoremTwoRoundsCycles : TheoremTwoRoundsCycles := by
  sorry

end Schedules
