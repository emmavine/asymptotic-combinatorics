module

public import CircularSchedules.Kernel.Count

/-!
# Steps of the proof

Each `def ... : Prop` below only states a step. `SeqMarginal` is proved in `Seq/Marginal.lean` and `ManyCycles` in
`Sparse/Main.lean`.
-/

@[expose] public section

namespace CircularSchedules
open Filter Finset Sequential Schedules Kernel
open scoped Topology Classical

noncomputable section

/-- Size of a block of the sample: `⌊N^0.65 / 2⌋`. -/
def ss (n : ℕ) : ℕ := ⌊((2 * n : ℕ) : ℝ) ^ (0.65 : ℝ) / 2⌋₊

/-- `p₀ = c / √N`. -/
def p0 (n : ℕ) : ℝ := c / Real.sqrt (2 * n : ℕ)

/-- The ordered `K`-tuples of disjoint perfect matchings. -/
def tuples (N K : ℕ) : Finset (Fin K → Equiv.Perm (Fin N)) := univ.filter IsSchedule

/-- Among the first `2 ss n` rounds of the sequential construction, `K` given ones are at most `1 + ε` times more
likely to be given matchings than for a uniform `K`-tuple of disjoint matchings. -/
def SeqMarginal : Prop :=
  ∀ (K : ℕ), ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (t : Fin K ↪ Fin (2 * ss n)) (τ : Fin K → Equiv.Perm (Fin (2 * n))),
    (∑ σ : Fin (2 * ss n) → Equiv.Perm (Fin (2 * n)), if ∀ i, σ (t i) = τ i then seqLaw (2 * n) (2 * ss n) σ else 0) ≤
      (1 + ε) * if IsSchedule τ then ((tuples (2 * n) K).card : ℝ)⁻¹ else 0

/-- Proposition 10 and its consequences. An almost regular graph of odd order whose adjacency matrix is close to a
constant matrix: Hamiltonian, groupable after the omission of any vertex, with many Hamiltonian cycles. This is
the statement of `Sparse.expander_hamiltonian`. -/
def ManyCycles : Prop :=
  ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℝ), m₀ ≤ Fintype.card V → Odd (Fintype.card V) → (Fintype.card V : ℝ) ^ ((2 : ℝ) / 5) ≤ d →
    (∀ v, |(G.degree v : ℝ) - d| ≤ η * d) →
    (∀ f g : V → ℝ, |∑ i, ∑ k, ((if G.Adj i k then (1 : ℝ) else 0) - d / Fintype.card V) * f i * g k| ≤
      η * d * (√(∑ i, f i ^ 2) * √(∑ k, g k ^ 2))) →
    G.IsHamiltonian ∧ (∀ v, ∃ ρ : Equiv.Perm V, ρ v = v ∧ ∀ k ≠ v, ρ (ρ k) = k ∧ G.Adj k (ρ k)) ∧
      ((1 - ε) * d / Real.exp 1) ^ Fintype.card V ≤ ((hamCycles G).ncard : ℝ)

end
end CircularSchedules
