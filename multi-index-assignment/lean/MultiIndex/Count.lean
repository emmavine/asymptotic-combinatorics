module

public import MultiIndex.Simplex

/-!
# Counting the assignments which contain given cells
-/

@[expose] public section

open Finset

namespace MultiIndex

variable {k n : ℕ}

/-- Permutations with prescribed values on `I`. -/
lemma card_perm_agree (ρ : Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    #{τ : Equiv.Perm (Fin n) | ∀ i ∈ I, τ i = ρ i} = (n - #I).factorial := by
  classical
  have h1 : #{τ : Equiv.Perm (Fin n) | ∀ i ∈ I, τ i = ρ i}
      = #{τ : Equiv.Perm (Fin n) | ∀ i, ¬ (i ∉ I) → τ i = i} := by
    refine card_bij (fun τ _ => ρ⁻¹ * τ) (fun τ hτ => ?_) (fun τ _ τ' _ h => mul_left_cancel h)
      fun τ hτ => ⟨ρ * τ, ?_, by simp⟩
    · simp only [mem_filter, mem_univ, true_and, not_not] at hτ ⊢
      intro i hi
      simp [hτ i hi]
    · simp only [mem_filter, mem_univ, true_and, not_not] at hτ ⊢
      intro i hi
      simp [hτ i hi]
  rw [h1, ← Fintype.card_subtype,
    ← Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm fun i => i ∉ I), Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype]
  have : ({i | i ∉ I} : Finset (Fin n)) = Iᶜ := by ext; simp
  rw [this, card_compl, Fintype.card_fin]

/-- Assignments which contain a given set of cells of `σ`. -/
lemma card_containing {σ : Assignment k n} {J : Finset (Cell k n)} (hJ : J ⊆ cells σ) :
    #{σ' : Assignment k n | J ⊆ cells σ'} ≤ (n - #J).factorial ^ (k - 1) := by
  classical
  have hinj : Set.InjOn Prod.fst (J : Set (Cell k n)) := by
    intro e he e' he' h
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hJ he)
    obtain ⟨i', -, rfl⟩ := mem_image.1 (hJ he')
    exact congrArg (cell σ) h
  have hcard : #(J.image Prod.fst) = #J := card_image_of_injOn hinj
  have hsub : ({σ' : Assignment k n | J ⊆ cells σ'} : Finset (Assignment k n)) ⊆
      Fintype.piFinset fun l => {τ : Equiv.Perm (Fin n) | ∀ i ∈ J.image Prod.fst, τ i = σ l i} := by
    intro σ' hσ'
    rw [mem_filter] at hσ'
    rw [Fintype.mem_piFinset]
    intro l
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.1 hi
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hJ he)
    obtain ⟨i', -, h⟩ := mem_image.1 (hσ'.2 he)
    have h1 : i' = i := congrArg Prod.fst h
    subst h1
    exact congrFun (congrArg Prod.snd h) l
  refine (card_le_card hsub).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp only [card_perm_agree, hcard, prod_const, card_univ, Fintype.card_fin]

/-- Members of a family whose set meets that of `σ` in `j` cells. -/
lemma card_overlap {G : Finset (Assignment k n)} {T : Assignment k n → Finset (Cell k n)}
    (hT : ∀ σ ∈ G, T σ ⊆ cells σ) {σ : Assignment k n} (hσ : σ ∈ G) {r : ℕ} (hr : #(T σ) = r)
    (j : ℕ) :
    #{σ' ∈ G | #(T σ' ∩ T σ) = j} ≤ r.choose j * (n - j).factorial ^ (k - 1) := by
  classical
  have hsub : ({σ' ∈ G | #(T σ' ∩ T σ) = j} : Finset (Assignment k n)) ⊆
      (powersetCard j (T σ)).biUnion fun J => {σ' : Assignment k n | J ⊆ cells σ'} := by
    intro σ' h
    rw [mem_filter] at h
    rw [mem_biUnion]
    refine ⟨T σ' ∩ T σ, mem_powersetCard.2 ⟨inter_subset_right, h.2⟩, ?_⟩
    rw [mem_filter]
    exact ⟨mem_univ _, inter_subset_left.trans (hT σ' h.1)⟩
  have h2 := card_biUnion_le_card_mul (powersetCard j (T σ))
    (fun J => ({σ' : Assignment k n | J ⊆ cells σ'} : Finset (Assignment k n)))
    ((n - j).factorial ^ (k - 1)) fun J hJ => by
      rw [mem_powersetCard] at hJ
      rw [← hJ.2]
      exact card_containing (hJ.1.trans (hT σ hσ))
  rw [card_powersetCard, hr] at h2
  exact (card_le_card hsub).trans h2

end MultiIndex
