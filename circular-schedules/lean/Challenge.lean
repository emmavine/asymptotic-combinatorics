module

public import Mathlib

/-!
# Circular orders of the rounds of a random one-factorization: the statements to read

This file imports only Mathlib. The `sorry` are intentional: these are the statements to be proved. They are proved
under the same names in the folder `CircularSchedules/`, imported by `Solution.lean`, with the same definitions.

`N = 2n`. A numbered one-factorization of `K_N` is a list `F` of `N - 1` perfect matchings (the rounds) which cover every edge
once: in the round `i`, the vertex `v` is matched with `F i v`. `prob N` is the uniform law on them. Two rounds are
*compatible* if their union has a Hamiltonian cycle; `compat F` is the graph of the compatible pairs of rounds.
The five main theorems are asymptotic, with no rate. The second part deduces the forms used in the article.
-/

@[expose] public section

namespace Sequential

/-- A perfect matching of the complete graph, as the involution which exchanges the two ends of every edge. -/
def IsMatching {N : ℕ} (σ : Equiv.Perm (Fin N)) : Prop := (∀ v, σ v ≠ v) ∧ ∀ v, σ (σ v) = v

/-- A numbered one-factorization of `K_N`: `N - 1` perfect matchings such that every pair of distinct vertices is matched
by exactly one of them. -/
def IsOneFactorization {N : ℕ} (F : Fin (N - 1) → Equiv.Perm (Fin N)) : Prop :=
  (∀ i, IsMatching (F i)) ∧ ∀ u v : Fin N, u ≠ v → ∃! i, F i u = v

end Sequential

namespace Schedules

open Sequential Filter Finset

open scoped Classical in
/-- All numbered one-factorizations of `K_N`. -/
noncomputable def factorizations (N : ℕ) : Finset (Fin (N - 1) → Equiv.Perm (Fin N)) :=
  univ.filter IsOneFactorization

open scoped Classical in
/-- The probability of an event under the uniform law on numbered one-factorizations. -/
noncomputable def prob (N : ℕ) (P : (Fin (N - 1) → Equiv.Perm (Fin N)) → Prop) : ℝ :=
  ((factorizations N).filter P).card / (factorizations N).card

end Schedules

namespace CircularSchedules

open Filter Finset Schedules
open scoped Topology

variable {N : ℕ}

/-- The graph on the vertices of `K_N` formed by two rounds. -/
def twoRounds (σ τ : Equiv.Perm (Fin N)) : SimpleGraph (Fin N) := SimpleGraph.fromRel fun u v => σ u = v ∨ τ u = v

/-- The graph `Γ(F)` on the rounds: two different rounds are joined when their union has a Hamiltonian cycle (Mathlib's
`SimpleGraph.IsHamiltonian`). The union of two disjoint perfect matchings is 2-regular, so it then IS this cycle. -/
def compat (F : Fin (N - 1) → Equiv.Perm (Fin N)) : SimpleGraph (Fin (N - 1)) :=
  SimpleGraph.fromRel fun i k => (twoRounds (F i) (F k)).IsHamiltonian

/-- `c = √(π/2) e^{1/2} = 2.066...` -/
noncomputable def c : ℝ := Real.sqrt (Real.pi / 2) * Real.exp (1 / 2)

/-! ## Theorem A: degrees and spectrum -/

open scoped Classical in
/-- **A(i).** With high probability ALL the rounds have `(1 + o(1)) c √N` compatible rounds. -/
def TheoremDegrees : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ => prob (2 * n) fun F =>
    ∀ i, |(((compat F).degree i : ℕ) : ℝ) - c * Real.sqrt (2 * n : ℕ)| ≤ ε * Real.sqrt (2 * n : ℕ)) atTop (𝓝 1)

open scoped Classical in
/-- **A(ii).** With high probability the adjacency matrix of `Γ(F)` is within `ε √N`, in operator norm, of the matrix whose
entries are all `c / √N`. (Written with bilinear forms: `|⟨f, (A - (c/√N) J) g⟩| ≤ ε √N ‖f‖ ‖g‖`.) -/
def TheoremSpectrum : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ => prob (2 * n) fun F => ∀ f g : Fin (2 * n - 1) → ℝ,
    |∑ i, ∑ k, ((if (compat F).Adj i k then (1 : ℝ) else 0) - c / Real.sqrt (2 * n : ℕ)) * f i * g k| ≤
      ε * Real.sqrt (2 * n : ℕ) * (Real.sqrt (∑ i, f i ^ 2) * Real.sqrt (∑ k, g k ^ 2))) atTop (𝓝 1)

/-! ## Theorem B: circular orders and groupings -/

/-- **B(i).** With high probability all the rounds can be placed on a circle so that the union of any two consecutive rounds,
including the last and the first, is a Hamiltonian cycle of `K_N`. -/
def TheoremCircle : Prop :=
  Tendsto (fun n : ℕ => prob (2 * n) fun F => (compat F).IsHamiltonian) atTop (𝓝 1)

/-- The rounds other than `i` are grouped in pairs (`k` with `ρ k`), and the union of each pair is a Hamiltonian cycle.
These cycles are then disjoint and cover all the edges of `K_N` outside the round `i`. -/
def GroupedWithout (F : Fin (N - 1) → Equiv.Perm (Fin N)) (i : Fin (N - 1)) : Prop :=
  ∃ ρ : Equiv.Perm (Fin (N - 1)), ρ i = i ∧ ∀ k, k ≠ i → ρ (ρ k) = k ∧ (compat F).Adj k (ρ k)

/-- **B(ii).** With high probability, for EVERY round `i` at once, the other rounds can be grouped in pairs whose unions are
Hamiltonian cycles. -/
def TheoremGrouping : Prop :=
  Tendsto (fun n : ℕ => prob (2 * n) fun F => ∀ i, GroupedWithout F i) atTop (𝓝 1)

/-! ## Theorem C: the number of circular orders -/

/-- Edge sets of the Hamiltonian cycles of `G` (no orientation, no base point). -/
def hamCycles {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  {E | ∃ a : V, ∃ p : G.Walk a a, p.IsHamiltonianCycle ∧ p.edges.toFinset = E}

/-- `h(F)`: the number of circular orders as in B(i), up to rotation and reflection. -/
noncomputable def circularOrders (F : Fin (N - 1) → Equiv.Perm (Fin N)) : ℕ := (hamCycles (compat F)).ncard

/-- **C.** `log h(F) = (N/2) log N + (log c - 1) N + o(N)` with high probability. (The error term also forces `h(F) > 0`
for large `N`, since `Real.log 0 = 0`.) -/
def TheoremCount : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ => prob (2 * n) fun F =>
    |Real.log (circularOrders F) - ((2 * n : ℕ) / 2 * Real.log (2 * n : ℕ) + (Real.log c - 1) * (2 * n : ℕ))| ≤
      ε * (2 * n : ℕ)) atTop (𝓝 1)

/-- Theorem A, part (i): all the degrees. -/
theorem theoremDegrees : TheoremDegrees := by
  sorry

/-- Theorem A, part (ii): the adjacency matrix. -/
theorem theoremSpectrum : TheoremSpectrum := by
  sorry

/-- Theorem B, part (i): a circular order of the rounds. -/
theorem theoremCircle : TheoremCircle := by
  sorry

/-- Theorem B, part (ii): the groupings in pairs. -/
theorem theoremGrouping : TheoremGrouping := by
  sorry

/-- Theorem C: the number of circular orders. -/
theorem theoremCount : TheoremCount := by
  sorry

end CircularSchedules

/-! ## The statements in the words of the article (`CircularSchedules/ArticleForm.lean`) -/

namespace CircularSchedules.ArticleForm
open Finset Filter Topology Schedules Sequential CircularSchedules
open scoped Classical

variable {N : ℕ}

/-- The one-factorizations as sets of rounds. -/
noncomputable def unordered (N : ℕ) : Finset (Finset (Equiv.Perm (Fin N))) := (factorizations N).image fun F => univ.image F

/-- `p₀ = c / √N` and `d₀ = (N - 1) p₀`, with `N = 2n`. -/
noncomputable def p₀ (n : ℕ) : ℝ := c / √(2 * n : ℕ)

noncomputable def d₀ (n : ℕ) : ℝ := ((2 * n : ℕ) - 1 : ℝ) * p₀ n

/-- The union of two rounds is Hamiltonian if and only if it IS a Hamilton cycle: some Hamiltonian cycle uses all its edges. -/
theorem union_is_cycle {N : ℕ} (hN : 3 ≤ N) {σ τ : Equiv.Perm (Fin N)} (hσ : IsMatching σ) (hτ : IsMatching τ) :
    (twoRounds σ τ).IsHamiltonian ↔
      ∃ a, ∃ p : (twoRounds σ τ).Walk a a, p.IsHamiltonianCycle ∧ ∀ e, e ∈ p.edges ↔ e ∈ (twoRounds σ τ).edgeSet := by
  sorry

/-- For a one-factorization, adjacency in `compat F` is: the rounds are different and their union is Hamiltonian. -/
theorem compat_adj {N : ℕ} (F : Fin (N - 1) → Equiv.Perm (Fin N)) (i k : Fin (N - 1)) :
    (compat F).Adj i k ↔ i ≠ k ∧ (twoRounds (F i) (F k)).IsHamiltonian := by
  sorry

/-- The probability of a property of the set of rounds is the same for the two laws. -/
theorem prob_unordered (P : Finset (Equiv.Perm (Fin N)) → Prop) :
    prob N (fun F => P (univ.image F)) = ((unordered N).filter P).card / (unordered N).card := by
  sorry

/-- Renumbering the rounds only relabels `Γ(F)`. -/
theorem compat_renumber (F : Fin (N - 1) → Equiv.Perm (Fin N)) (π : Equiv.Perm (Fin (N - 1))) (i k : Fin (N - 1)) :
    (compat (F ∘ π)).Adj i k ↔ (compat F).Adj (π i) (π k) := by
  sorry

/-- The decomposition in B(ii): with the grouping `ρ`, an edge `uv` lies in the union of a pair `{k, ρ k}`, `k ≠ i`, if and only
if it is not in the round `i`, and this pair is then unique. (Each union is a Hamilton cycle by `union_is_cycle`.) -/
theorem decomposition {F : Fin (N - 1) → Equiv.Perm (Fin N)} (hF : IsOneFactorization F) {i : Fin (N - 1)}
    {ρ : Equiv.Perm (Fin (N - 1))} (h0 : ρ i = i) (h : ∀ k, k ≠ i → ρ (ρ k) = k ∧ (compat F).Adj k (ρ k)) {u v : Fin N} (huv : u ≠ v) :
    (F i u = v → ∀ k, k ≠ i → ¬ (twoRounds (F k) (F (ρ k))).Adj u v) ∧
    (F i u ≠ v → ∃ k, k ≠ i ∧ (twoRounds (F k) (F (ρ k))).Adj u v ∧
      ∀ m, m ≠ i → (twoRounds (F m) (F (ρ m))).Adj u v → m = k ∨ m = ρ k) := by
  sorry

/-- **Theorem A(i)**, as in the article, with `d₀ = D p₀`. -/
theorem theoremA_degrees : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ => prob (2 * n) fun F =>
    ∀ i, (1 - ε) * d₀ n ≤ (compat F).degree i ∧ ((compat F).degree i : ℝ) ≤ (1 + ε) * d₀ n) atTop (𝓝 1) := by
  sorry

/-- **Theorem A(ii)**, as in the article: eigenvalues with multiplicity, and the Euclidean operator norm. -/
theorem theoremA_spectrum : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ => prob (2 * n) fun F =>
    (∀ hA : ((compat F).adjMatrix ℝ).IsHermitian, ∃ i₀, (∀ j, hA.eigenvalues j ≤ hA.eigenvalues i₀) ∧
      ∀ j, j ≠ i₀ → |hA.eigenvalues j| ≤ ε * d₀ n) ∧
    ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) ((compat F).adjMatrix ℝ - Matrix.of fun _ _ => p₀ n) :
      EuclideanSpace ℝ (Fin (2 * n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n - 1)))‖ ≤ ε * d₀ n) atTop (𝓝 1) := by
  sorry

theorem theoremB : Tendsto (fun n : ℕ => prob (2 * n) fun F => (compat F).IsHamiltonian ∧ ∀ i, GroupedWithout F i) atTop (𝓝 1) := by
  sorry

/-- **Theorem C**, both forms. -/
theorem theoremC : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => prob (2 * n) fun F =>
      |Real.log (circularOrders F) - ((2 * n : ℕ) - 1 : ℝ) * (Real.log (d₀ n) - 1)| ≤ e n * (2 * n : ℕ)) atTop (𝓝 1) := by
  sorry

end CircularSchedules.ArticleForm
