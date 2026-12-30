module

public import PermutationDecompositions.Permutations.Moves

@[expose] public section

/-! Enough disjoint axes from the incidence bound. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Equiv

namespace Permutations

variable {s n : ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {ι : Γ →* Equiv.Perm (Fin n)} {T : Finset Γ} (h : Sparse s ι T)

def hits (i : Fin n) : Finset ↥T := univ.filter fun t => i ∈ (scheme h).supp t

theorem hits_bound (i : Fin n) :
    2 * 1701 * s * (hits h i).card ≤ T.card := by
  have hs : (hits h i).image Subtype.val ⊆ T.filter fun t => ι t i ≠ i := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨t.property,Perm.mem_support.mp (mem_filter.mp ht).2⟩
  have hc := card_le_card hs
  rw [card_image_of_injective _ Subtype.val_injective] at hc
  exact (Nat.mul_le_mul_left _ hc).trans (h.incidence i)

theorem room (hs : 2 ≤ s) : (scheme h).Room 1701 := by
  intro t
  let X := (scheme h).supp t
  have hx : X.card ≤ s := h.size t.val t.property
  have hb : (univ.filter fun u => ¬ Disjoint ((scheme h).supp t) ((scheme h).supp u))
      ⊆ X.biUnion (hits h) := by
    intro u hu
    obtain ⟨i,hi,hu'⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hu).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hu'⟩⟩
  rw [Fintype.card_coe]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s by omega)
  rw [← mul_assoc,mul_comm s (2*1701)]
  refine (Nat.mul_le_mul_left _ ((card_le_card hb).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _ ∈ X, T.card := sum_le_sum fun i _ => hits_bound h i
    _ = X.card * T.card := by simp
    _ ≤ s * T.card := Nat.mul_le_mul_right _ hx

end Permutations

end

end PermutationDecompositions
