module

public import SpanningTree.Local
public import SpanningTree.Blocks

/-!
# Large degrees give large boundaries of small sets
-/

@[expose] public section

open Finset
open scoped Classical

namespace SpanningTree
namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] {M : MGraph V E}

lemma smallCut_of_deg (hM : M.Simple) {d : ℕ} (hd : ∀ v, d ≤ M.deg v) : M.SmallCut d := by
  intro A hA hAd
  -- edges at `v` leaving `A`
  let X : V → Finset E := fun v => univ.filter fun e => M.Crosses {v} e ∧ M.Crosses A e
  have h1 : ∀ v ∈ A, d + 1 ≤ (X v).card + A.card := by
    intro v hv
    have a1 : univ.filter (M.Crosses {v}) ⊆ X v ∪ univ.filter (M.Back (A.erase v) v) := by
      intro e he
      have := hM.1 e
      simp only [X, mem_filter, mem_univ, true_and, mem_union, Crosses, Back, mem_singleton,
        mem_erase] at *
      by_cases b1 : M.src e = v
      · have b2 : M.tgt e ≠ v := fun h => this (b1.trans h.symm)
        by_cases b3 : M.tgt e ∈ A
        · exact Or.inr (Or.inl ⟨b1, b2, b3⟩)
        · refine Or.inl ⟨he, fun h => b3 (h.1 (b1 ▸ hv))⟩
      · have b2 : M.tgt e = v := by by_contra h; exact he ⟨fun h' => absurd h' b1, fun h' => absurd h' h⟩
        by_cases b3 : M.src e ∈ A
        · exact Or.inr (Or.inr ⟨b2, b1, b3⟩)
        · refine Or.inl ⟨he, fun h => b3 (h.2 (b2 ▸ hv))⟩
    have a2 := (Finset.card_le_card a1).trans (Finset.card_union_le _ _)
    have a3 := card_back hM (A.erase v) v
    have a4 : (A.erase v).card + 1 = A.card := Finset.card_erase_add_one hv
    have a5 : d ≤ (univ.filter (M.Crosses {v})).card := hd v
    omega
  have h2 : ∑ v ∈ A, (X v).card ≤ (univ.filter (M.Crosses A)).card := by
    have disj : (A : Set V).PairwiseDisjoint X := by
      intro v hv w hw hvw
      refine Finset.disjoint_left.2 fun e he he' => ?_
      simp only [X, mem_filter, mem_univ, true_and, Crosses, mem_singleton] at he he'
      have hv := mem_coe.1 hv
      have hw := mem_coe.1 hw
      by_cases b1 : M.src e = v
      · have b2 : M.tgt e = w := by
          by_contra h
          exact he'.1 ⟨fun h' => absurd (b1.symm.trans h') hvw, fun h' => absurd h' h⟩
        exact he.2 ⟨fun _ => b2 ▸ hw, fun _ => b1 ▸ hv⟩
      · have b2 : M.tgt e = v := by
          by_contra h; exact he.1 ⟨fun h' => absurd h' b1, fun h' => absurd h' h⟩
        have b3 : M.src e = w := by
          by_contra h
          exact he'.1 ⟨fun h' => absurd h' h, fun h' => absurd (b2.symm.trans h') hvw⟩
        exact he.2 ⟨fun _ => b2 ▸ hv, fun _ => b3 ▸ hw⟩
    rw [← Finset.card_biUnion disj]
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨v, _, h⟩ := Finset.mem_biUnion.1 he
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.2⟩
  have h3 := Finset.card_nsmul_le_sum A (fun v => (X v).card) (d + 1 - A.card)
    fun v hv => by have := h1 v hv; omega
  refine le_trans ?_ (h3.trans h2)
  have hA1 := Finset.card_pos.2 hA
  obtain ⟨k, hk⟩ : ∃ k, d = A.card + k := ⟨d - A.card, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, A.card = j + 1 := ⟨A.card - 1, by omega⟩
  rw [hk, hj, smul_eq_mul, show j + 1 + k + 1 - (j + 1) = k + 1 by omega]
  nlinarith

end MGraph
end SpanningTree
