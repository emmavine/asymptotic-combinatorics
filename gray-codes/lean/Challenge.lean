module

public import Mathlib

/-!
# The number of Hamiltonian cycles of the hypercube

This file states the results with Mathlib only. It is the file to read. The proofs are in `Solution.lean`.

Let `H n` be the number of unoriented Hamiltonian cycles of the hypercube `Q_n`, that is, of cyclic binary Gray codes of
length `n`, counted up to the starting word and the direction. Three statements are proved:

* `mainTheorem`: there are `K` and `n₀` with `|log (H n) / 2^n - (log n - 1)| ≤ K * log n / n` for all `n ≥ n₀`;
* `rootEstimate`: `H n ^ (1 / 2^n) = n / e + O(log n)`;
* `rootLimit`: `(e / n) * H n ^ (1 / 2^n)` tends to `1`.

In Problem P12 of T. Mütze, *Combinatorial Gray codes — an updated survey* (arXiv:2202.01280), which asks for the constant
`λ` in `H n ^ (1 / 2^n) = (λ + o(1)) * n / e`, this gives `λ = 1`. The constants `K` and `n₀` are not explicit. `Real.log` is
the natural logarithm, with `Real.log 0 = 0`.
-/

@[expose] public section

namespace Statement

open SimpleGraph Filter Topology

/-- The hypercube `Q_n`: words of `n` bits, adjacent when they differ in exactly one bit. -/
def cube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun _ h => by simp at h⟩

instance (n : ℕ) : DecidableRel (cube n).Adj := fun x y =>
  inferInstanceAs (Decidable (hammingDist x y = 1))

/-- The edge sets of the Hamiltonian cycles of `G`. A cycle is identified with its set of edges, so that neither the
starting point nor the direction of travel is counted. -/
def hamCycleEdgeSets {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  {E | ∃ a : V, ∃ p : G.Walk a a, p.IsHamiltonianCycle ∧ p.edges.toFinset = E}

/-- `H n`: the number of (unoriented) Hamiltonian cycles of `Q_n`, that is, of cyclic binary Gray codes of length `n`
counted up to the starting word and the direction. -/
noncomputable def H (n : ℕ) : ℕ := (hamCycleEdgeSets (cube n)).ncard

/-- `log (H n) / 2^n = log n - 1 + O(log n / n)`. -/
def MainTheorem : Prop :=
  ∃ K : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    |Real.log (H n) / 2 ^ n - (Real.log n - 1)| ≤ K * Real.log n / n

/-- `H n ^ (1 / 2^n) = n / e + O(log n)`. -/
def RootEstimate : Prop :=
  (fun n : ℕ => (H n : ℝ) ^ (1 / (2 : ℝ) ^ n) - n / Real.exp 1)
    =O[atTop] (fun n : ℕ => Real.log n)

/-- `(e / n) · H n ^ (1 / 2^n)` tends to `1`. -/
def RootLimit : Prop :=
  Tendsto (fun n : ℕ => Real.exp 1 / n * (H n : ℝ) ^ (1 / (2 : ℝ) ^ n)) atTop (𝓝 1)

/-- `log (H n) / 2^n = log n - 1 + O(log n / n)`. -/
theorem mainTheorem : MainTheorem := by
  sorry

/-- `H n ^ (1 / 2^n) = n / e + O(log n)`. -/
theorem rootEstimate : RootEstimate := by
  sorry

/-- `(e / n) · H n ^ (1 / 2^n)` tends to `1`. -/
theorem rootLimit : RootLimit := by
  sorry

end Statement
