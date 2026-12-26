module

public import Mathlib

/-!
# Greedy choice with forbidden values, conflicts and bounded loads
-/

@[expose] public section

namespace Groups.RectProof

open Finset

/-- Choose `g i` for `i ∈ s`, one after the other, outside `S i`, different from the values of the neighbours of `i`, such that
the total weight of each value stays at most `w₀ + T`. -/
theorem greedy {ι β : Type*} [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β] (s : Finset ι) (w : ι → ℕ)
    (S : ι → Finset β) (N : ι → ι → Prop) [DecidableRel N] (symm : ∀ i i', N i i' → N i' i) {w₀ T q : ℕ}
    (hw : ∀ i ∈ s, w i ≤ w₀) (hW : ∑ i ∈ s, w i ≤ q * T)
    (hc : ∀ i ∈ s, (S i).card + (s.filter (N i)).card + q < Fintype.card β) :
    ∃ g : ι → β, (∀ i ∈ s, g i ∉ S i) ∧ (∀ i ∈ s, ∀ i' ∈ s, i ≠ i' → N i i' → g i ≠ g i') ∧
      ∀ b, ∑ i ∈ s.filter (fun i => g i = b), w i ≤ w₀ + T := by
  -- the same statement for every subset
  suffices H : ∀ t ⊆ s, ∃ g : ι → β, (∀ i ∈ t, g i ∉ S i) ∧ (∀ i ∈ t, ∀ i' ∈ t, i ≠ i' → N i i' → g i ≠ g i') ∧
      ∀ b, ∑ i ∈ t.filter (fun i => g i = b), w i ≤ w₀ + T from H s le_rfl
  intro t
  induction t using Finset.induction with
  | empty =>
    intro _
    exact ⟨fun _ => Classical.arbitrary β, by simp, by simp, by simp⟩
  | insert a t ha ih =>
    intro hts
    have has : a ∈ s := hts (mem_insert_self _ _)
    have hts' : t ⊆ s := fun i hi => hts (mem_insert_of_mem hi)
    obtain ⟨g, g1, g2, g3⟩ := ih hts'
    set load : β → ℕ := fun b => ∑ i ∈ t.filter (fun i => g i = b), w i with hload
    set Ov := univ.filter fun b => T < load b with hOv
    have ov : Ov.card ≤ q := by
      have h1 : Ov.card * (T + 1) ≤ q * T := by
        calc Ov.card * (T + 1) ≤ ∑ b ∈ Ov, load b := by
              rw [← smul_eq_mul]
              exact card_nsmul_le_sum _ _ _ fun b hb => (mem_filter.1 hb).2
          _ ≤ ∑ b, load b := sum_le_sum_of_subset (subset_univ _)
          _ = ∑ i ∈ t, w i := sum_fiberwise t g w
          _ ≤ ∑ i ∈ s, w i := sum_le_sum_of_subset hts'
          _ ≤ q * T := hW
      by_contra h
      have h2 : q + 1 ≤ Ov.card := by omega
      have h3 := Nat.mul_le_mul_right (T + 1) h2
      nlinarith
    set Bad := S a ∪ (s.filter (N a)).image g ∪ Ov with hBad
    have hb : Bad.card < Fintype.card β := by
      have h1 : Bad.card ≤ _ := card_union_le (S a ∪ (s.filter (N a)).image g) Ov
      have h2 := card_union_le (S a) ((s.filter (N a)).image g)
      have h3 : ((s.filter (N a)).image g).card ≤ (s.filter (N a)).card := card_image_le
      have h4 := hc a has
      omega
    obtain ⟨b, hbn⟩ : ∃ b, b ∉ Bad := by
      by_contra h
      have : Bad = univ := eq_univ_iff_forall.2 fun b => not_not.1 fun hb => h ⟨b, hb⟩
      rw [this, card_univ] at hb
      exact lt_irrefl _ hb
    simp only [hBad, mem_union, not_or] at hbn
    obtain ⟨⟨b1, b2⟩, b3⟩ := hbn
    have ne : ∀ i ∈ t, i ≠ a := fun i hi h => ha (h ▸ hi)
    have gn : ∀ i ∈ t, N a i → b ≠ g i := fun i hi h e =>
      b2 (mem_image.2 ⟨i, mem_filter.2 ⟨hts' hi, h⟩, e.symm⟩)
    refine ⟨Function.update g a b, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne i hi)]; exact g1 i hi
    · intro i hi i' hi' hne hN
      rcases mem_insert.1 hi with h1 | hi <;> rcases mem_insert.1 hi' with h2 | hi'
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, Function.update_self, Function.update_of_ne (ne i' hi')]
        exact gn i' hi' (h1 ▸ hN)
      · rw [h2, Function.update_self, Function.update_of_ne (ne i hi)]
        exact (gn i hi (symm _ _ (h2 ▸ hN))).symm
      · rw [Function.update_of_ne (ne i hi), Function.update_of_ne (ne i' hi')]
        exact g2 i hi i' hi' hne hN
    · intro b'
      have e : t.filter (fun i => Function.update g a b i = b') = t.filter fun i => g i = b' :=
        filter_congr fun i hi => by rw [Function.update_of_ne (ne i hi)]
      rw [filter_insert, Function.update_self]
      split_ifs with h
      · subst h
        rw [sum_insert (fun h => ha (mem_filter.1 h).1), e]
        have : ∑ i ∈ t.filter (fun i => g i = b), w i ≤ T := by
          by_contra h
          exact b3 (mem_filter.2 ⟨mem_univ _, not_le.1 h⟩)
        have := hw a has
        omega
      · rw [e]; exact g3 b'

end Groups.RectProof
