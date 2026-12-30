module

public import Mathlib

@[expose] public section

/-! Hamilton decompositions in permutation graphs and Cartesian products. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {V : Type}

/- The edge-partition definitions agree with those of exact-hamilton-decompositions,
   Decomp.Meaning. They do not label, orient, or root the cycles. -/
/-- The sets of edges of the Hamiltonian cycles of `G`. -/
def hamiltonianCycles [DecidableEq V] (G : SimpleGraph V) : Set (Set (Sym2 V)) :=
  {E | ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle ∧ E = {e | e ∈ p.edges}}

/-- The sets of edges of the perfect matchings of `G`. -/
def perfectMatchings (G : SimpleGraph V) : Set (Set (Sym2 V)) := {E | ∃ M : G.Subgraph, M.IsPerfectMatching ∧ E = M.edgeSet}

/-- The partitions `P` of the set of edges of `G` into `⌊d / 2⌋` Hamiltonian cycles and `d % 2` perfect matchings. -/
def exactPartitions [DecidableEq V] (G : SimpleGraph V) (d : ℕ) : Set (Set (Set (Sym2 V))) :=
  {P | (∅ ∉ P ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = G.edgeSet) ∧ (P ∩ hamiltonianCycles G).ncard = d / 2 ∧
    (P \ hamiltonianCycles G).ncard = d % 2 ∧ P \ hamiltonianCycles G ⊆ perfectMatchings G}

/-- Degree, existence, and an additive error on the logarithm of the number of partitions. -/
def Estimate [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (ε : ℝ) : Prop :=
  (∀ x, (G.neighborSet x).ncard = d) ∧
  0 < (exactPartitions G d).ncard ∧
  |Real.log (exactPartitions G d).ncard - (Fintype.card V : ℝ) * d / 2 * (Real.log d - 2)| ≤
    ε * (Fintype.card V * (d : ℝ))

/-- The undirected Cayley graph, with right multiplication as the step. -/
def cayley {Γ : Type} [Group Γ] (T : Finset Γ) : SimpleGraph Γ where
  Adj x y := x ≠ y ∧ (x⁻¹ * y ∈ T ∨ y⁻¹ * x ∈ T)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- All two-letter exchanges. -/
def allSwaps (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun p => p.IsSwap

/-- Exchanges of consecutive letters in the linear order, without wraparound. -/
def adjacentSwaps : (n : ℕ) → Finset (Equiv.Perm (Fin n))
  | 0 => ∅
  | n+1 => univ.image fun i : Fin n => Equiv.swap i.castSucc i.succ

def CompleteTranspositions : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Estimate (cayley (allSwaps n)) (n.choose 2) ε

def BubbleSort : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Estimate (cayley (adjacentSwaps n)) (n-1) ε

/-- A faithful permutation representation containing all even permutations,
and a symmetric generating set of small support and low incidence. -/
structure Sparse {n : ℕ} {Γ : Type} [Group Γ] (s : ℕ)
    (ι : Γ →* Equiv.Perm (Fin n)) (T : Finset Γ) : Prop where
  faithful : Function.Injective ι
  large : alternatingGroup (Fin n) ≤ ι.range
  one : 1 ∉ T
  inverse : ∀ t ∈ T, t⁻¹ ∈ T
  generates : Subgroup.closure (↑T : Set Γ) = ⊤
  size : ∀ t ∈ T, (ι t).support.card ≤ s
  incidence : ∀ i : Fin n, 2 * 1701 * s * (T.filter fun t => ι t i ≠ i).card ≤ T.card

def SmallSupports : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ]
      (ι : Γ →* Equiv.Perm (Fin n)) (T : Finset Γ), Sparse s ι T → Estimate (cayley T) T.card ε

/-- Exactly one coordinate changes, along an edge in its factor. -/
def cartesian {r : ℕ} {X : Fin r → Type} (G : ∀ i, SimpleGraph (X i)) :
    SimpleGraph (∀ i, X i) where
  Adj x y := ∃ i, (G i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j
  symm := ⟨by
    rintro x y ⟨i, h, h'⟩
    exact ⟨i, h.symm, fun j hj => (h' j hj).symm⟩⟩
  loopless := ⟨by
    rintro x ⟨i,h,_⟩
    exact h.ne rfl⟩

/-- Many regular factors, of polynomial order, with no dominant degree. -/
def ManyFactors : Prop :=
  ∀ C η : ℝ, 0 < C → 0 < η → η < 1 → ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀,
    ∀ (X : Fin r → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
      (G : ∀ i, SimpleGraph (X i)) (d : Fin r → ℕ),
      (∀ i, (G i).Connected) → (∀ i, 0 < d i) →
      (∀ i x, ((G i).neighborSet x).ncard = d i) →
      (∀ i, (Fintype.card (X i) : ℝ) ≤ (r : ℝ) ^ C) →
      (∀ i, (d i : ℝ) ≤ ((∑ j, d j : ℕ) : ℝ) ^ (1-η)) →
      Estimate (cartesian G) (∑ i, d i) ε

/-- The ten pairs from a five-element set. -/
abbrev PairVertex := {S : Finset (Fin 5) // S.card = 2}

/-- Two vertices of the Petersen graph are neighbours when the pairs are disjoint. -/
def petersen : SimpleGraph PairVertex where
  Adj x y := x ≠ y ∧ Disjoint x.1 y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def PetersenPowers : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀,
    Estimate (cartesian (X := fun _ : Fin r => PairVertex) (fun _ => petersen)) (3*r) ε

/-! The two parts of Theorem 1.1, Theorems 1.2 and 1.3, and Corollary 1.4.
Each exercise includes existence and the estimate for the logarithm of the count. -/

theorem complete_transpositions : CompleteTranspositions := by
  sorry

theorem bubble_sort : BubbleSort := by
  sorry

theorem small_supports : SmallSupports := by
  sorry

theorem many_factors : ManyFactors := by
  sorry

theorem petersen_powers : PetersenPowers := by
  sorry

end

end PermutationDecompositions
