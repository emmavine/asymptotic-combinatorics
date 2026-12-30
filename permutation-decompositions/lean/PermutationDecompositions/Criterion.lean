module

public import PermutationDecompositions.Statement
public import PermutationDecompositions.Meaning
public import Decomp.Count.Main

@[expose] public section

/-! The host criterion in the edge-partition convention. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Decomp Decomp.Count

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Passing from sets of spanning subgraphs to the edge partitions of the statement. -/
theorem estimate_of_count {G : SimpleGraph V} {d : ℕ} {ε : ℝ} (hd : IsRegular G d)
    (h : CountEstimate G d ε) : Estimate G d ε := by
  have he : numDec G d = (exactPartitions G d).ncard :=
    Meaning.numDec_eq_partitions
  unfold CountEstimate at h
  rw [he, Nat.card_eq_fintype_card] at h
  exact ⟨hd,h⟩

/-- Only the polynomial-degree case of the host criterion is used. -/
theorem criterion (a B A : ℝ) (ha : 0 < a) (ha' : a < 1) (hB : 1 ≤ B) (hA : 1 ≤ A)
    (nn : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) (d : ℕ) (I J : Finset V), N ≤ Fintype.card V →
      IsHost a B A nn (scale V) G d I J →
      (∃ ν, PatternLaw a A (1/2) (scale V) G d I J ν) → Estimate G d ε := by
  obtain ⟨N,h⟩ := Decomp.Count.hostCounting a B A (1/2) ha ha' hB hA (by norm_num) nn ε hε
  refine ⟨N,?_⟩
  intro X _ _ _ G d I J hN hG hP
  exact estimate_of_count hG.regular (h X G d I J hN hG hP)

end

end PermutationDecompositions
