module

public import PermutationDecompositions.Words.Short
public import PermutationDecompositions.Support.Counting

@[expose] public section

/-! Stabilization of the sets of short words of bounded permutation support. -/

namespace PermutationDecompositions.Words

open Equiv Equiv.Perm Finset
open scoped Classical

variable {s n : ℕ} {Γ : Type} [Group Γ]
variable {ι : Γ →* Perm (Fin n)} {T : Finset Γ}

private theorem stabilize {α : Type} (A : ℕ → Finset α) (Q : ℕ)
    (hmono : ∀ i, A i ⊆ A (i+1)) (hcard : ∀ i, (A i).card ≤ Q) :
    ∃ i ≤ Q, A i = A (i+1) := by
  by_contra! h
  have grow (i : ℕ) (hi : i ≤ Q+1) : i ≤ (A i).card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have lt : (A i).card < (A (i+1)).card := by
        by_contra! hle
        exact h i (by omega) (eq_of_subset_of_card_le (hmono i) hle)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) lt)
  exact (Nat.not_succ_le_self Q) ((grow (Q+1) le_rfl).trans (hcard _))

private noncomputable def nearby (s : ℕ) (ι : Γ →* Perm (Fin n)) (T : Finset Γ) (i : ℕ) :=
  univ.filter fun p : Perm (Fin n) => p.support.card ≤ s ∧ HasWord ι T p (2*i+1)

private theorem mem_nearby {p : Perm (Fin n)} {i : ℕ} :
    p ∈ nearby s ι T i ↔ p.support.card ≤ s ∧ HasWord ι T p (2*i+1) := by
  simp only [nearby, mem_filter, mem_univ, true_and]

private theorem conjugate_range (hn : s+5 ≤ n) (h : Sparse s ι T)
    {t : Γ} (ht : t ∈ T) (g : Γ) :
    HasWord ι T (ι g * ι t * (ι g)⁻¹) (2 * n^(2*s) + 1) := by
  have hmono (i : ℕ) : nearby s ι T i ⊆ nearby s ι T (i+1) := by
    intro p hp
    obtain ⟨hs, hw⟩ := mem_nearby.mp hp
    exact mem_nearby.mpr ⟨hs, hw.mono (by omega)⟩
  have hcard (i : ℕ) : (nearby s ι T i).card ≤ n^(2*s) := by
    have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    simpa only [card_univ, Fintype.card_fin] using
      Support.bound_sharp (s := s) univ hu (nearby s ι T i)
        (fun p hp => ⟨subset_univ _, (mem_nearby.mp hp).1⟩)
  obtain ⟨i, hi, he⟩ := stabilize _ _ hmono hcard
  have hg : ι g * ι t * (ι g)⁻¹ ∈ nearby s ι T i := by
    refine generated_induction h (P := fun x => ι x * ι t * (ι x)⁻¹ ∈ nearby s ι T i)
      ?_ ?_ g
    · rw [map_one, inv_one, one_mul, mul_one]
      exact mem_nearby.mpr ⟨h.size _ ht, (HasWord.generator ht).mono (by omega)⟩
    · intro u hu x hx
      rw [he, map_mul, mul_inv_rev]
      have hw := (mem_nearby.mp hx).2.conjugate h hu
      have ha : ι u * ι x * ι t * ((ι x)⁻¹ * (ι u)⁻¹) =
          ι u * (ι x * ι t * (ι x)⁻¹) * (ι u)⁻¹ := by simp only [mul_assoc]
      rw [ha, mem_nearby, card_support_conj]
      exact ⟨(mem_nearby.mp hx).1, hw.mono (by omega)⟩
  exact (mem_nearby.mp hg).2.mono (by omega)

/-- Parity correction by a swap outside the support, as in
`alternatingGroup.isConj_of`, also works when the generator is odd. -/
theorem conjugate_generator (hn : s+5 ≤ n) (h : Sparse s ι T)
    {t : Γ} (ht : t ∈ T) (π : Perm (Fin n)) :
    HasWord ι T (π * ι t * π⁻¹) (2 * n^(2*s) + 1) := by
  have even_case (σ : Perm (Fin n)) (hσ : sign σ = 1) :
      HasWord ι T (σ * ι t * σ⁻¹) (2 * n^(2*s) + 1) := by
    obtain ⟨g, rfl⟩ := h.large (mem_alternatingGroup.mpr hσ)
    exact conjugate_range hn h ht g
  rcases Int.units_eq_one_or (sign π) with he | ho
  · exact even_case π he
  have h2 : 1 < (ι t).supportᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    have := h.size t ht
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  have hd : Equiv.Perm.Disjoint (swap a b) (ι t) := by
    rw [disjoint_iff_disjoint_support, support_swap hab, disjoint_insert_left,
      disjoint_singleton_left]
    exact ⟨mem_compl.mp ha, mem_compl.mp hb⟩
  have hw := even_case (π * swap a b) (by rw [map_mul, ho, sign_swap hab, Int.units_mul_self])
  simpa [mul_assoc, hd.commute.eq] using hw

end PermutationDecompositions.Words
