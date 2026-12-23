module

public import Mathlib

@[expose] public section

/-!
# The statements, with Mathlib only

This file imports nothing from the proof. It contains the definitions and the statements to read.
They are proved in `Audit/Equivalence.lean`.
-/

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

end Statement
