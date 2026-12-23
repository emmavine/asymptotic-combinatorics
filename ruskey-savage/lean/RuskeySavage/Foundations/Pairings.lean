module

public import RuskeySavage.Foundations.Definitions
public import RuskeySavage.Foundations.EdgeSets

@[expose] public section

/-!
# Pairing the elements of an even set
-/

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

namespace Pairings

section Generic

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma deg_singleton (e : Sym2 α) (v : α) : deg {e} v = if v ∈ e then 1 else 0 := by
  unfold deg
  split_ifs with h
  · rw [filter_singleton, ite_eq_left h, card_singleton]
  · rw [filter_singleton, ite_eq_right h, card_empty]

lemma exists_pairing_even : ∀ S : Finset α, Even S.card →
    ∃ P : Finset (Sym2 α), IsPerfectMatchingOn ⊤ S P := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, ⟨⟨fun e he => absurd he (notMem_empty e), fun v => by simp [deg]⟩,
        fun v hv => absurd hv (notMem_empty v)⟩⟩
    have h2 : 1 < S.card := by
      obtain ⟨k, hk⟩ := hS
      have := card_pos.2 ⟨a, ha⟩
      omega
    obtain ⟨b, hbS, hba⟩ := exists_mem_ne h2 a
    have hS'mem : ∀ x, x ∈ (S.erase a).erase b ↔ x ∈ S ∧ x ≠ a ∧ x ≠ b := by
      intro x; simp only [mem_erase]; tauto
    have hS'S : (S.erase a).erase b ⊂ S :=
      ((erase_ssubset (mem_erase.2 ⟨hba, hbS⟩)).trans_subset (erase_subset _ _))
    have hcard : ((S.erase a).erase b).card + 2 = S.card := by
      have h1 := card_erase_add_one (mem_erase.2 ⟨hba, hbS⟩ : b ∈ S.erase a)
      have h2 := card_erase_add_one ha
      omega
    have hS'even : Even ((S.erase a).erase b).card := by
      obtain ⟨k, hk⟩ := hS
      exact ⟨k - 1, by omega⟩
    obtain ⟨P', hP'⟩ := ih _ hS'S hS'even
    have hP'in : ∀ e ∈ P', ∀ v ∈ e, v ∈ S ∧ v ≠ a ∧ v ≠ b :=
      fun e he v hv => (hS'mem v).1 ((hP'.1.1 e he).2 v hv)
    have hnot : s(a, b) ∉ P' := fun h => (hP'in _ h a (Sym2.mem_mk_left a b)).2.1 rfl
    have hz : ∀ v ∈ s(a, b), deg P' v = 0 := by
      intro v hv
      apply deg_eq_zero_iff.2
      intro e he hve
      have := hP'in e he v hve
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact this.2.1 rfl
      · exact this.2.2 rfl
    refine ⟨insert s(a, b) P', ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro e he
      rcases mem_insert.1 he with rfl | he
      · refine ⟨(SimpleGraph.mem_edgeSet _).2 ((SimpleGraph.top_adj _ _).2 hba.symm), ?_⟩
        intro v hv
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact ha
        · exact hbS
      · exact ⟨(hP'.1.1 e he).1, fun v hv => (hP'in e he v hv).1⟩
    · intro v
      rw [deg_insert hnot]
      by_cases hv : v ∈ s(a, b)
      · rw [ite_eq_left hv, hz v hv]
      · rw [ite_eq_right hv]; have := hP'.1.2 v; omega
    · intro v hv
      rw [deg_insert hnot]
      by_cases hv' : v ∈ s(a, b)
      · rw [ite_eq_left hv', hz v hv']
      · rw [ite_eq_right hv']
        have : v ∈ (S.erase a).erase b :=
          (hS'mem v).2 ⟨hv, fun h => hv' (h ▸ Sym2.mem_mk_left _ _),
            fun h => hv' (h ▸ Sym2.mem_mk_right _ _)⟩
        simpa using hP'.2 v this

end Generic

end Pairings

end RuskeySavage
