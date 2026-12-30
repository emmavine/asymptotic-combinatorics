module

public import PermutationDecompositions.Permutations.Thin

@[expose] public section

/-! All letters move and the group has factorial order up to a factor of two. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Equiv

namespace Permutations

variable {s n : ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {ι : Γ →* Equiv.Perm (Fin n)} {T : Finset Γ} (h : Sparse s ι T)

include h in
theorem moving (hn : 3 ≤ n) (i : Fin n) : ∃ t ∈ T, ι t i ≠ i := by
  have hn' : 3 ≤ Nat.card (Fin n) := by simpa using hn
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have : MulAction.IsPretransitive (alternatingGroup (Fin n)) (Fin n) :=
    alternatingGroup.isPretransitive_of_three_le_card _ hn'
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨p,hp⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin n)) i j
  change p.val i = j at hp
  obtain ⟨g,hg⟩ := h.large p.property
  have hm : g ∈ Subgroup.closure (↑T : Set Γ) := by rw [h.generates]; trivial
  by_contra! hfix
  have he : ι g i = i := by
    refine Subgroup.closure_induction_left (p := fun x _ => ι x i = i) ?_ ?_ ?_ hm
    · simp
    · intro t ht x _ e
      rw [map_mul,Perm.mul_apply,e,hfix t ht]
    intro t ht x _ e
    rw [map_mul,Perm.mul_apply,e,hfix _ (h.inverse _ ht)]
  rw [hg,hp] at he
  exact hj he

include h in
theorem cover (hn : 3 ≤ n) : n ≤ s*T.card := by
  have hu : univ ⊆ T.biUnion (fun t => (ι t).support) := by
    intro i _
    obtain ⟨t,ht,hi⟩ := moving h hn i
    exact mem_biUnion.mpr ⟨t,ht,Perm.mem_support.mpr hi⟩
  have hs : ∑ t ∈ T, (ι t).support.card ≤ ∑ _ ∈ T, s := sum_le_sum h.size
  simpa [mul_comm] using ((card_le_card hu).trans card_biUnion_le).trans hs

include h in
theorem order_range (hn : 3 ≤ n) :
    n.factorial ≤ 2*Fintype.card Γ ∧ Fintype.card Γ ≤ n.factorial := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hs (p : alternatingGroup (Fin n)) : ∃ g, ι g = p.val := h.large p.property
  choose f hf using hs
  have hi : Function.Injective f := by
    intro p q e
    exact Subtype.ext (by rw [← hf p,← hf q,e])
  have he : n.factorial = 2*Fintype.card (alternatingGroup (Fin n)) := by
    rw [two_mul_card_alternatingGroup,Fintype.card_perm,Fintype.card_fin]
  constructor
  · rw [he]
    exact Nat.mul_le_mul_left _ (Fintype.card_le_of_injective f hi)
  simpa only [Fintype.card_perm,Fintype.card_fin] using
    Fintype.card_le_of_injective ι h.faithful

theorem factorial_lower (n : ℕ) : 2^n ≤ 2*n.factorial := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,Nat.factorial_succ]
    rcases n with _|n
    · norm_num
    have := Nat.mul_le_mul_right (n+1).factorial (show 2 ≤ n+1+1 by omega)
    omega

end Permutations

end

end PermutationDecompositions
