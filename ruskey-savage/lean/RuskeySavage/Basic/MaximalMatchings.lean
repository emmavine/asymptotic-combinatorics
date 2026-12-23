module

public import RuskeySavage.Statement
public import RuskeySavage.Basic.FreeExponent

@[expose] public section

/-!
# Maximal matchings and free edges

`Wcount M s` is the number of free edges (outside `M`) of direction `s`. For a maximal matching, two uncovered
vertices are not adjacent, so every direction has at least as many free edges as there are uncovered vertices.
-/

namespace Combined

open Finset SimpleGraph RuskeySavage

/-- Two uncovered vertices of a maximal matching are not adjacent. -/
theorem not_adj_of_uncovered {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {M : Finset (Sym2 α)} (hM : IsMaximalMatchingOf G M) {v w : α} (hv : v ∈ uncovered M)
    (hw : w ∈ uncovered M) : ¬ G.Adj v w := by
  intro h
  have hv0 : deg M v = 0 := (mem_filter.1 hv).2
  have hw0 : deg M w = 0 := (mem_filter.1 hw).2
  have hnot : s(v, w) ∉ M := fun he => deg_eq_zero_iff.1 hv0 _ he (Sym2.mem_mk_left v w)
  refine hM.2 s(v, w) h hnot ⟨fun e he => ?_, fun u => ?_⟩
  · rcases mem_insert.1 he with rfl | he
    · exact h
    · exact hM.1.1 e he
  · rw [deg_insert hnot]
    split_ifs with hu
    · rcases Sym2.mem_iff.1 hu with rfl | rfl
      · omega
      · omega
    · exact hM.1.2 u

/-- For a maximal matching, every direction has at least as many free edges as there are uncovered
vertices. -/
theorem card_uncovered_le_Wcount {n : ℕ} {M : Finset (Sym2 (V n))}
    (hM : IsMaximalMatchingOf (Q n) M) (s : Fin n) : (uncovered M).card ≤ Wcount M s := by
  classical
  unfold Wcount
  refine card_le_card_of_injOn (fun v => s(v, RuskeySavage.flip s v)) (fun v hv => ?_) ?_
  · have hv0 : deg M v = 0 := (mem_filter.1 (mem_coe.1 hv)).2
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨⟨edge_flip_mem s v, fun he => deg_eq_zero_iff.1 hv0 _ he (Sym2.mem_mk_left _ _)⟩, v, rfl⟩
  · intro v hv w hw h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd (h1 ▸ (adj_flip s w).symm) (not_adj_of_uncovered hM hv hw)

end Combined
