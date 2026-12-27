module

public import Schedules.Statement

/-!
# Statements: ordering the rounds of almost every schedule in a circle

This file uses Mathlib, `Sequential/Statement.lean` (`IsMatching`, `IsOneFactorization`) and `Schedules/Statement.lean`
(`prob N`, the uniform law on the numbered one-factorizations of `K_N`). It only states: a `def Theorem... : Prop` is NOT
a proof. The proofs are the theorems of `Main.lean`.

`N = 2n`; `F : Fin (N - 1) → Equiv.Perm (Fin N)`: in the round `i`, the vertex `v` is matched with `F i v`.
All theorems are asymptotic, with no rate.
-/

@[expose] public section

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

end CircularSchedules
