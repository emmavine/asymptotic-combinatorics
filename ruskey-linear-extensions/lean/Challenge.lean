module

public import Mathlib

/-!
# Listing the linear extensions of a finite poset by adjacent exchanges: the statements to read

This file imports only Mathlib. `α` is a finite partially ordered set with `n = Fintype.card α` elements.

* A *linear extension* is a listing `x 0, x 1, ..., x (n - 1)` of the elements of `α` compatible with the order.
* Two linear extensions are *adjacent* if one is obtained from the other by exchanging two consecutive entries.
* A *jump* of `x` is a position `i` such that `x i` and `x (i + 1)` are incomparable.
* The *parity gap* is the difference (in absolute value) between the numbers of even and odd linear extensions.

The four theorems at the end are the statements to be proved; their `sorry` are intentional. They are proved under the same
names in the modules imported by `Solution.lean`, with the same definitions (`Ruskey/Statement.lean`).
-/

@[expose] public section

namespace Ruskey

open Finset Filter Topology

section Defs

variable (α : Type) [Fintype α] [PartialOrder α]

/-- Linear extensions of `α`, as bijections from positions to elements: smaller elements come first. -/
def LinExt : Type := {x : Fin (Fintype.card α) ≃ α // ∀ i j, x i < x j → i < j}

noncomputable instance : Fintype (LinExt α) := by
  classical exact inferInstanceAs (Fintype {x : Fin (Fintype.card α) ≃ α // ∀ i j, x i < x j → i < j})

noncomputable instance : DecidableEq (LinExt α) := Classical.decEq _

variable {α}

/-- `y` is obtained from `x` by exchanging the entries at the positions `i` and `i + 1`. -/
def SwapAt (x y : LinExt α) (i : ℕ) : Prop :=
  ∃ h : i + 1 < Fintype.card α, y.1 = (Equiv.swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩).trans x.1

/-- The number of positions `i` such that `x i` and `x (i + 1)` are incomparable. -/
noncomputable def jumps (x : LinExt α) : ℕ :=
  {i : ℕ | ∃ h : i + 1 < Fintype.card α, ¬ x.1 ⟨i, Nat.lt_of_succ_lt h⟩ ≤ x.1 ⟨i + 1, h⟩ ∧
    ¬ x.1 ⟨i + 1, h⟩ ≤ x.1 ⟨i, Nat.lt_of_succ_lt h⟩}.ncard

variable (α)

/-- The graph of the linear extensions of `α`; edges are the exchanges of two consecutive entries. -/
def extGraph : SimpleGraph (LinExt α) := SimpleGraph.fromRel fun x y => ∃ i, SwapAt x y i

/-- Number of even linear extensions minus number of odd ones, in absolute value. The parity is computed with an
arbitrary labelling of `α`; the value does not depend on it (`Ruskey.parityGap_eq`). -/
noncomputable def parityGap : ℕ :=
  (∑ x : LinExt α, ((Equiv.Perm.sign (x.1.trans (Fintype.equivFin α)) : ℤˣ) : ℤ)).natAbs

/-- The graph has a Hamiltonian path. -/
def HasHamiltonianPath {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (x y : V) (p : G.Walk x y), p.IsHamiltonian

/-- The edge sets of the Hamiltonian cycles, i.e. the undirected Hamiltonian cycles. -/
def hamCycles {V : Type} [DecidableEq V] (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  {E | ∃ (x : V) (p : G.Walk x x), p.IsHamiltonianCycle ∧ p.edges.toFinset = E}

end Defs

/-- **Hamiltonian cycles and paths.** For every `a > 0`, if `n` is large and every linear extension has at least `n ^ a`
jumps, then the graph has a Hamiltonian cycle iff there are as many even as odd linear extensions, and a
Hamiltonian path iff these two numbers differ by at most one. -/
def HamiltonicityTheorem : Prop :=
  ∀ a : ℝ, 0 < a → ∃ n₀ : ℕ, ∀ (α : Type) [Fintype α] [PartialOrder α], n₀ ≤ Fintype.card α →
    (∀ x : LinExt α, (Fintype.card α : ℝ) ^ a ≤ jumps x) →
      ((extGraph α).IsHamiltonian ↔ parityGap α = 0) ∧ (HasHamiltonianPath (extGraph α) ↔ parityGap α ≤ 1)

/-- The same for posets with a large antichain. -/
def WidthCorollary : Prop :=
  ∀ a : ℝ, 0 < a → ∃ n₀ : ℕ, ∀ (α : Type) [Fintype α] [PartialOrder α], n₀ ≤ Fintype.card α →
    (∃ s : Finset α, IsAntichain (· ≤ ·) (s : Set α) ∧ (Fintype.card α : ℝ) ^ a ≤ s.card) →
      ((extGraph α).IsHamiltonian ↔ parityGap α = 0) ∧ (HasHamiltonianPath (extGraph α) ↔ parityGap α ≤ 1)

/-- **Number of Hamiltonian cycles**: `exp (∑ x, (log (jumps x) - 1) + o(N))`, with `N` the number of linear
extensions and `o(N)` uniform over all the posets considered. -/
def CountingTheorem : Prop :=
  ∀ a : ℝ, 0 < a → ∃ (n₀ : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
    ∀ (α : Type) [Fintype α] [PartialOrder α], n₀ ≤ Fintype.card α →
    (∀ x : LinExt α, (Fintype.card α : ℝ) ^ a ≤ jumps x) → parityGap α = 0 →
      |Real.log ((hamCycles (extGraph α)).ncard) - ∑ x : LinExt α, (Real.log (jumps x) - 1)| ≤
        ε (Fintype.card α) * Fintype.card (LinExt α)

open Classical in
/-- **A random Hamiltonian cycle** (oriented: a permutation `σ` of the linear extensions with a single orbit, `σ x` being
the successor of `x`) which uses each arc `x → y` of the graph with probability
`(1 + O(n ^ (-a))) * (1 / jumps x + 1 / jumps y) / 2`. -/
def LawTheorem : Prop :=
  ∀ a : ℝ, 0 < a → ∃ (n₀ : ℕ) (C : ℝ), ∀ (α : Type) [Fintype α] [PartialOrder α], n₀ ≤ Fintype.card α →
    (∀ x : LinExt α, (Fintype.card α : ℝ) ^ a ≤ jumps x) → parityGap α = 0 →
    ∃ ν : Equiv.Perm (LinExt α) → ℝ, (∀ σ, 0 ≤ ν σ) ∧ ∑ σ, ν σ = 1 ∧
      (∀ σ, ν σ ≠ 0 → (∀ x y, σ.SameCycle x y) ∧ ∀ x, (extGraph α).Adj x (σ x)) ∧
      ∀ x y, (extGraph α).Adj x y →
        |(∑ σ with σ x = y, ν σ) - ((jumps x : ℝ)⁻¹ + (jumps y : ℝ)⁻¹) / 2| ≤
          C * (Fintype.card α : ℝ) ^ (-a) * (((jumps x : ℝ)⁻¹ + (jumps y : ℝ)⁻¹) / 2)

/-! ## The theorems -/

/-- Hamiltonian cycles and paths, for posets all of whose linear extensions have many jumps. -/
theorem hamiltonicity : HamiltonicityTheorem := sorry

/-- The same for posets with a large antichain. -/
theorem width : WidthCorollary := sorry

/-- The number of Hamiltonian cycles. -/
theorem counting : CountingTheorem := sorry

/-- A random Hamiltonian cycle with almost prescribed arc probabilities. -/
theorem law : LawTheorem := sorry

end Ruskey
