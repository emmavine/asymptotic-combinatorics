module

public import IndepPos.Main

/-!
# Bipartite graphs
-/

@[expose] public section

namespace IndepPos

open Finset IndepGray

/-- If the complement of `R` is independent too, the sets avoiding `R` form a cube. -/
lemma partGap_of_indep_compl {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : Finset V) (hA : ∀ a ∉ R, ∀ b ∉ R, ¬ H.Adj a b) : PartGap H R 1 := by
  intro f
  obtain ⟨c, hc⟩ := cube_gap f Rᶜ
  refine ⟨c, ?_⟩
  have e : univ.filter (fun X : Finset V => (∀ a ∈ X, ∀ b ∈ X, ¬ H.Adj a b) ∧ Disjoint X R) = Rᶜ.powerset := by
    ext X
    rw [mem_filter, mem_powerset, subset_compl_iff_disjoint_right]
    refine ⟨fun h => h.2.2, fun h => ⟨mem_univ _, fun a ha b hb => ?_, h⟩⟩
    exact hA a (disjoint_left.1 h ha) b (disjoint_left.1 h hb)
  rw [e, one_mul]; exact hc

/-- **Large bipartite graphs of bounded degree satisfy both parity criteria.** No hypothesis is assumed. -/
theorem bipartiteStatement : BipartiteStatement := by
  intro Δ
  obtain ⟨n₀, h⟩ := partStatement Δ 0 (1 / 2) (by norm_num)
  refine ⟨n₀, fun V _ _ H _ hn hb hdeg => ?_⟩
  obtain ⟨c⟩ := hb
  have key : ∀ i : Fin 2, (Fintype.card V : ℝ) / 2 ≤ (univ.filter fun v => c v = i).card →
      CycleCriterion H ∧ PathCriterion H := by
    intro i hi
    refine h V H (univ.filter fun v => c v = i) hn hdeg ?_ (by linarith) ?_
    · intro a ha b hb hadj
      rw [mem_filter] at ha hb
      exact c.valid hadj (ha.2.trans hb.2.symm)
    · rw [pow_zero]
      refine partGap_of_indep_compl H _ fun a ha b hb hadj => ?_
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact c.valid hadj (by omega)
  have hsum : (univ.filter fun v => c v = 0).card + (univ.filter fun v => c v = 1).card = Fintype.card V := by
    rw [← card_univ, ← card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => c v = 0)]
    congr 2
    ext v; simp only [mem_filter, mem_univ, true_and]; omega
  have hsum' : ((univ.filter fun v => c v = 0).card : ℝ) + (univ.filter fun v => c v = 1).card = Fintype.card V := by
    exact_mod_cast hsum
  rcases le_total ((Fintype.card V : ℝ) / 2) (univ.filter fun v => c v = 0).card with h0 | h0
  · exact key 0 h0
  · exact key 1 (by linarith)

end IndepPos
