module

public import BlockLaws.Examples.Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-! # Agreement counts and private cells of mutually orthogonal Latin squares -/

@[expose] public section

namespace BlockLaws.Examples

open Finset
noncomputable section

variable {n D : ℕ} {S T : Family n D}

theorem agreeing_self (S : Family n D) (d : Fin D) :
    (agreeing S d d).card = n ^ 2 := by
  simp [agreeing, sq]

/-- Every diagonal pair of symbols occurs in exactly one cell. -/
theorem orthogonal_agreeing {d e : Fin D} (h : Orthogonal (S d) (S e)) :
    (agreeing S d e).card = n := by
  rw [agreeing, card_filter]
  refine (Function.Bijective.sum_comp h
    (fun p : Fin n × Fin n => if p.1 = p.2 then (1 : ℕ) else 0)).trans ?_
  rw [Fintype.sum_prod_type]
  simp

theorem orthogonal_agreement {d e : Fin D} (h : Orthogonal (S d) (S e)) :
    agreement S d e = 1 / (n : ℝ) := by
  rw [agreement, orthogonal_agreeing h]
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp

theorem MOLS.agreement_eq (hS : MOLS S) (hT : MOLS T) :
    agreement S = agreement T := by
  funext d e
  by_cases h : d = e
  · subst e
    rw [agreement, agreement, agreeing_self, agreeing_self]
  · rw [orthogonal_agreement (hS.pairwise d e h),
      orthogonal_agreement (hT.pairwise d e h)]

/-- Every cell is private or agrees with at least one other square. -/
theorem cover_cells (S : Family n D) (d : Fin D) :
    univ ⊆ proper S d ∪ (univ.erase d).biUnion (agreeing S d) := by
  intro p _
  rw [mem_union]
  by_cases hp : p ∈ proper S d
  · exact Or.inl hp
  · simp only [proper, mem_filter, mem_univ, true_and] at hp
    push Not at hp
    obtain ⟨e, hne, he⟩ := hp
    exact Or.inr (mem_biUnion.mpr
      ⟨e, mem_erase.mpr ⟨hne.symm, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩)

/-- The union bound may count a multiply shared cell more than once. -/
theorem MOLS.private_count (hS : MOLS S) (d : Fin D) :
    n ^ 2 ≤ (proper S d).card + (D - 1) * n := by
  calc
    n ^ 2 = (univ : Finset (Fin n × Fin n)).card := by simp [sq]
    _ ≤ (proper S d ∪ (univ.erase d).biUnion (agreeing S d)).card :=
      card_le_card (cover_cells S d)
    _ ≤ (proper S d).card + ((univ.erase d).biUnion (agreeing S d)).card :=
      card_union_le _ _
    _ ≤ (proper S d).card + ∑ e ∈ univ.erase d, (agreeing S d e).card :=
      Nat.add_le_add_left card_biUnion_le _
    _ = (proper S d).card + ∑ _e ∈ univ.erase d, n := by
      congr 1
      refine sum_congr rfl fun e he => ?_
      exact orthogonal_agreeing (hS.pairwise d e (mem_erase.mp he).1.symm)
    _ = (proper S d).card + (D - 1) * n := by
      simp [card_erase_of_mem (mem_univ d)]

theorem MOLS.private_half (hS : MOLS S) (hn : 2 * D ≤ n) :
    Private S (1 / 2) := by
  intro d
  have h : n ^ 2 ≤ 2 * (proper S d).card := by
    nlinarith [hS.private_count d, Nat.mul_le_mul_right n hn,
      Nat.mul_le_mul_right n (Nat.sub_le D 1)]
  have hr : (n : ℝ) ^ 2 ≤ 2 * ((proper S d).card : ℝ) := by exact_mod_cast h
  linarith

end
end BlockLaws.Examples
