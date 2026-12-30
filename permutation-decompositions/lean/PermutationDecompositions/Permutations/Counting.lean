module

public import PermutationDecompositions.Permutations.Incidence
public import PermutationDecompositions.Support.Counting

@[expose] public section

/-! Two bounds for internal incidence. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Equiv

namespace Permutations

variable {s n : ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {ι : Γ →* Equiv.Perm (Fin n)} {T : Finset Γ} (h : Sparse s ι T)

/-- Internal moves at a letter. -/
def internalSet (X : Finset (Fin n)) (i : Fin n) : Finset ↥T :=
  univ.filter fun t => i ∈ (scheme h).supp t ∧ (scheme h).supp t ⊆ X

theorem internal_le (X : Finset (Fin n)) (hx : X.Nonempty)
    (U : Finset ↥T) (hu : ∀ t ∈ U, (scheme h).supp t ⊆ X) :
    U.card ≤ X.card^(2*s) := by
  let f := fun t : ↥T => ι t.val
  have hf : Function.Injective f := h.faithful.comp Subtype.val_injective
  rw [← card_image_of_injective U hf]
  apply Support.bound_sharp X hx
  intro t ht
  obtain ⟨u,hu',rfl⟩ := mem_image.mp ht
  exact ⟨hu u hu',h.size _ u.property⟩

theorem sum_internal (X : Finset (Fin n)) :
    ∑ i ∈ X, (internalSet h X i).card ≤ s * T.card := by
  calc
    _ = ∑ i ∈ X, ∑ t : ↥T, if i ∈ (scheme h).supp t ∧ (scheme h).supp t ⊆ X
        then 1 else 0 := by simp [internalSet,← sum_filter]
    _ ≤ ∑ _ : ↥T, s := by
      rw [sum_comm]
      apply sum_le_sum
      intro t _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have he : X.filter (fun i => i ∈ (scheme h).supp t ∧ (scheme h).supp t ⊆ X)
          ⊆ (scheme h).supp t := fun _ hi => (mem_filter.mp hi).2.1
      exact (card_le_card he).trans (h.size _ t.property)
    _ = _ := by simp [mul_comm]

theorem min_incidence (X : Finset (Fin n)) (hx : X.Nonempty) :
    ∃ i ∈ X, (internalSet h X i).card ≤ X.card^(2*s) ∧
      X.card * (internalSet h X i).card ≤ s * T.card := by
  obtain ⟨i,hi,hm⟩ := X.exists_min_image (fun i => (internalSet h X i).card) hx
  refine ⟨i,hi,internal_le h X hx _ (fun t ht => (mem_filter.mp ht).2.2),?_⟩
  have hb : ∑ _ ∈ X, (internalSet h X i).card ≤ ∑ j ∈ X, (internalSet h X j).card :=
    sum_le_sum hm
  simpa using hb.trans (sum_internal h X)

include h in
theorem degree_bound (hn : 0 < n) : T.card ≤ n^(2*s) := by
  have hx : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  simpa using internal_le h _ hx univ (fun _ _ => subset_univ _)

end Permutations

end

end PermutationDecompositions
