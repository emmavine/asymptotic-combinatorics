module

public import Mathlib

@[expose] public section

/-!
# Choices made one after the other

Each task has its own letters, which it may use although they are forbidden. The tasks are ordered by a real parameter,
and the number of forbidden letters is bounded in terms of this parameter.
-/

namespace Duplex.Patch
open Finset
open scoped Classical

variable {V Cell Task : Type*} {A : Cell → Finset V}

/-- In a family of cells which are disjoint except for the letters of `own`, each forbidden letter excludes at most one cell. -/
theorem exists_avoid {F : Finset Cell} {own W : Finset V} (hF : ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → A e ∩ A e' ⊆ own)
    (hW : #W < #F) : ∃ e ∈ F, A e ∩ W ⊆ own := by
  by_contra! hn
  have h : ∀ e ∈ F, ∃ v ∈ W, v ∈ A e ∧ v ∉ own := fun e he => by
    obtain ⟨v, hv, ho⟩ := not_subset.mp (hn e he)
    exact ⟨v, (mem_inter.mp hv).2, (mem_inter.mp hv).1, ho⟩
  obtain ⟨e₀, he₀⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hW)
  have : Nonempty V := ⟨(h e₀ he₀).choose⟩
  choose! w hw hA ho using h
  obtain ⟨e, he, e', he', hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hW (f := w) fun e he => hw e he
  have h1 := hA e' he'
  rw [← heq] at h1
  exact ho e he (hF e he e' he' hne (mem_inter.mpr ⟨hA e he, h1⟩))

/-- **Greedy choice.** The conclusion does not mention the order: a letter common to two tasks is an own letter of one of them. -/
theorem greedy (S : Finset Task) (stage : Task → ℝ) (own base : Task → Finset V) (cost cap : Task → ℝ)
    (good : Task → Finset Cell → Prop) (h3 : ∀ e, #(A e) ≤ 3)
    (hreal : ∀ δ ∈ S, ∀ W : Finset V, (#W : ℝ) ≤ cap δ →
      ∃ J, good δ J ∧ (#J : ℝ) ≤ cost δ ∧ ∀ e ∈ J, A e ∩ W ⊆ own δ)
    (hcost : ∀ δ ∈ S, 0 ≤ cost δ)
    (hcap : ∀ δ ∈ S, (#(base δ) : ℝ) + 3 * ∑ δ' ∈ S with stage δ' ≤ stage δ, cost δ' ≤ cap δ) :
    ∃ J : Task → Finset Cell, (∀ δ ∈ S, good δ (J δ) ∧ (#(J δ) : ℝ) ≤ cost δ ∧ ∀ e ∈ J δ, A e ∩ base δ ⊆ own δ) ∧
      ∀ δ ∈ S, ∀ δ' ∈ S, δ ≠ δ' → ∀ e ∈ J δ, ∀ e' ∈ J δ', A e ∩ A e' ⊆ own δ ∪ own δ' := by
  suffices key : ∀ S' ⊆ S, ∃ J : Task → Finset Cell,
      (∀ δ ∈ S', good δ (J δ) ∧ (#(J δ) : ℝ) ≤ cost δ ∧ ∀ e ∈ J δ, A e ∩ base δ ⊆ own δ) ∧
      ∀ δ ∈ S', ∀ δ' ∈ S', δ ≠ δ' → ∀ e ∈ J δ, ∀ e' ∈ J δ', A e ∩ A e' ⊆ own δ ∪ own δ' from key S Subset.rfl
  intro S'
  induction S' using Finset.induction_on_max_value stage with
  | empty => exact fun _ => ⟨fun _ => ∅, by simp, by simp⟩
  | insert x s hx hmax ih =>
    intro hs
    obtain ⟨J, h1, h2⟩ := ih ((subset_insert _ _).trans hs)
    have hxS := hs (mem_insert_self _ _)
    set U : Finset V := s.biUnion fun δ => (J δ).biUnion fun e => A e \ own δ
    have hU : (#U : ℝ) ≤ 3 * ∑ δ' ∈ S with stage δ' ≤ stage x, cost δ' := by
      have h4 : #U ≤ ∑ δ ∈ s, 3 * #(J δ) := card_biUnion_le.trans (sum_le_sum fun δ _ => by
        rw [mul_comm]
        exact card_biUnion_le_card_mul _ _ _ fun e _ => (card_le_card sdiff_subset).trans (h3 e))
      calc (#U : ℝ) ≤ ∑ δ ∈ s, 3 * (#(J δ) : ℝ) := by exact_mod_cast h4
        _ ≤ ∑ δ ∈ s, 3 * cost δ := sum_le_sum fun δ hδ => by linarith [(h1 δ hδ).2.1]
        _ = 3 * ∑ δ ∈ s, cost δ := (mul_sum _ _ _).symm
        _ ≤ 3 * ∑ δ' ∈ S with stage δ' ≤ stage x, cost δ' := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine sum_le_sum_of_subset_of_nonneg ?_ ?_
          swap; · intro δ hδ _; exact hcost δ (mem_filter.mp hδ).1
          exact fun δ hδ => mem_filter.mpr ⟨hs (mem_insert_of_mem hδ), hmax δ hδ⟩
    obtain ⟨I, hI, hIc, hIW⟩ := hreal x hxS (base x ∪ U) (by
      have : (#(base x ∪ U) : ℝ) ≤ #(base x) + #U := by exact_mod_cast card_union_le _ _
      linarith [hcap x hxS])
    have hne : ∀ δ ∈ s, Function.update J x I δ = J δ := fun δ hδ =>
      Function.update_of_ne (fun h : δ = x => hx (h ▸ hδ)) _ _
    have hnew : ∀ δ ∈ s, ∀ e ∈ I, ∀ e' ∈ J δ, A e ∩ A e' ⊆ own x ∪ own δ := fun δ hδ e he e' he' v hv => by
      obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
      by_cases ho : v ∈ own δ
      · exact mem_union_right _ ho
      · refine mem_union_left _ (hIW e he (mem_inter.mpr ⟨hv1, mem_union_right _ ?_⟩))
        exact mem_biUnion.mpr ⟨δ, hδ, mem_biUnion.mpr ⟨e', he', mem_sdiff.mpr ⟨hv2, ho⟩⟩⟩
    refine ⟨Function.update J x I, fun δ hδ => ?_, fun δ hδ δ' hδ' hdd e he e' he' => ?_⟩
    · rcases mem_insert.mp hδ with rfl | hδ
      · rw [Function.update_self]
        exact ⟨hI, hIc, fun e he => (inter_subset_inter_left subset_union_left).trans (hIW e he)⟩
      · rw [hne δ hδ]; exact h1 δ hδ
    · rcases mem_insert.mp hδ with h | h <;> rcases mem_insert.mp hδ' with h' | h'
      · exact absurd (h.trans h'.symm) hdd
      · rw [h, Function.update_self] at he; rw [hne δ' h'] at he'
        rw [h]; exact hnew δ' h' e he e' he'
      · rw [h', Function.update_self] at he'; rw [hne δ h] at he
        rw [inter_comm, union_comm, h']
        exact hnew δ h e' he' e he
      · rw [hne δ h] at he; rw [hne δ' h'] at he'
        exact h2 δ h δ' h' hdd e he e' he'

end Duplex.Patch
