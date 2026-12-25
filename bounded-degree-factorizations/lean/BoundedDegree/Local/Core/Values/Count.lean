module

public import BoundedDegree.Local.Core.Values.Expand

@[expose] public section

/-!
# Placements of a connected shape with one vertex forced into a set
-/

namespace BoundedDegree.Local.Core

open Finset BoundedDegree BoundedDegree.Cum BoundedDegree.Local

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] {N j : ℕ}

open scoped Classical in
theorem count_root (G : SimpleGraph (Fin N)) (hG : IsRegular G j) (adj : I → Prop) [DecidablePred adj]
    (s0 s1 : I → V) (hc : Conn s0 s1) (u0 : V) (T : Finset (Fin N)) (hN : 0 < N) :
    ∃ ca cc : ℕ, ca + cc + 1 = Fintype.card V ∧ ca ≤ (univ.filter adj).card
      ∧ cc ≤ (univ.filter fun i => ¬adj i).card
      ∧ (univ.filter fun f : V → Fin N => f u0 ∈ T ∧ ∀ i, adj i → G.Adj (f (s0 i)) (f (s1 i))).card
          ≤ T.card * j ^ ca * N ^ cc := by
  classical
  have : Nonempty V := ⟨u0⟩
  have : NeZero N := ⟨hN.ne'⟩
  set C : Finset V → Finset I → Finset (V → Fin N) := fun A E =>
    univ.filter fun f => (∀ u ∉ A, f u = 0) ∧ f u0 ∈ T ∧ ∀ i ∈ E, adj i → G.Adj (f (s0 i)) (f (s1 i)) with hC
  have grow : ∀ k, k < Fintype.card V → ∃ A : Finset V, ∃ E : Finset I, u0 ∈ A ∧ A.card = k + 1
      ∧ (∀ i ∈ E, s0 i ∈ A ∧ s1 i ∈ A) ∧ (E.filter adj).card + (E.filter fun i => ¬adj i).card = k
      ∧ (C A E).card ≤ T.card * j ^ (E.filter adj).card * N ^ (E.filter fun i => ¬adj i).card := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{u0}, ∅, by simp, by simp, by simp, by simp, ?_⟩
      simp only [filter_empty, card_empty, pow_zero, mul_one]
      have hmap : (C {u0} ∅).card ≤ T.card := by
        refine card_le_card_of_injOn (fun f => f u0) (fun f hf => ?_)
          fun f hf g hg h => funext fun u => ?_
        · rw [hC, mem_coe, mem_filter] at hf
          exact mem_coe.2 hf.2.2.1
        rw [hC, mem_coe, mem_filter] at hf hg
        by_cases hu : u = u0
        · rw [hu]; exact h
        · rw [hf.2.1 u (by simpa using hu), hg.2.1 u (by simpa using hu)]
      simpa using hmap
    | succ k ih =>
      intro hk
      obtain ⟨A, E, hu0, hA, hE, hk', hcount⟩ := ih (by omega)
      have hex : ∃ i, ¬(s0 i ∈ A ↔ s1 i ∈ A) := by
        by_contra h
        push Not at h
        have hne : A.Nonempty := card_pos.1 (by omega)
        have := hc (· ∈ A) h hne
        have hAu : A = univ := eq_univ_of_forall this
        rw [hAu, card_univ] at hA
        omega
      obtain ⟨i, hi⟩ := hex
      have hiE : i ∉ E := fun h => hi (iff_of_true (hE i h).1 (hE i h).2)
      obtain ⟨w, u, hwA, huA, hw01⟩ : ∃ w u, w ∉ A ∧ u ∈ A
          ∧ ((s0 i = u ∧ s1 i = w) ∨ (s0 i = w ∧ s1 i = u)) := by
        by_cases h0 : s0 i ∈ A
        · exact ⟨s1 i, s0 i, fun h => hi (iff_of_true h0 h), h0, Or.inl ⟨rfl, rfl⟩⟩
        · have h1 : s1 i ∈ A := by
            by_contra h
            exact hi (iff_of_false h0 h)
          exact ⟨s0 i, s1 i, h0, h1, Or.inr ⟨rfl, rfl⟩⟩
      have hend : s0 i ∈ insert w A ∧ s1 i ∈ insert w A := by
        rcases hw01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1]; exact ⟨mem_insert_of_mem huA, mem_insert_self _ _⟩
        · rw [h0, h1]; exact ⟨mem_insert_self _ _, mem_insert_of_mem huA⟩
      set d : ℕ := if adj i then j else N with hd
      have hfib : (C (insert w A) (insert i E)).card ≤ d * (C A E).card := by
        refine card_le_mul_card_image_of_maps_to (f := fun f => Function.update f w 0)
          (fun f hf => ?_) d fun g hg => ?_
        · rw [hC, mem_filter] at hf ⊢
          have hu0w : u0 ≠ w := fun h => hwA (h ▸ hu0)
          refine ⟨mem_univ _, fun x hx => ?_, by rw [Function.update_of_ne hu0w]; exact hf.2.2.1, fun k hk ha => ?_⟩
          · rcases eq_or_ne x w with rfl | hxw
            · simp
            rw [Function.update_of_ne hxw]
            exact hf.2.1 x (by simp [hxw, hx])
          · have h0 : s0 k ≠ w := fun h => hwA (h ▸ (hE k hk).1)
            have h1 : s1 k ≠ w := fun h => hwA (h ▸ (hE k hk).2)
            rw [Function.update_of_ne h0, Function.update_of_ne h1]
            exact hf.2.2.2 k (mem_insert_of_mem hk) ha
        · set Nb : Finset (Fin N) := if adj i then univ.filter (fun y => G.Adj (g u) y) else univ with hNb
          have hNbc : Nb.card = d := by
            rw [hNb, hd]
            split_ifs
            · rw [← hG (g u), ← Set.ncard_coe_finset]
              congr 1
              ext y; simp
            · simp
          rw [← hNbc]
          refine card_le_card_of_injOn (fun f => f w) (fun f hf => ?_) fun f hf f' hf' h => ?_
          · rw [mem_coe, mem_filter] at hf
            obtain ⟨hf, hfg⟩ := hf
            rw [hC, mem_filter] at hf
            rw [mem_coe, hNb]
            split_ifs with ha
            · rw [mem_filter]
              refine ⟨mem_univ _, ?_⟩
              have huw : u ≠ w := fun h => hwA (h ▸ huA)
              have hgu : g u = f u := by rw [← hfg, Function.update_of_ne huw]
              have := hf.2.2.2 i (mem_insert_self _ _) ha
              rcases hw01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
              · rw [h0, h1] at this; rwa [hgu]
              · rw [h0, h1] at this; rw [hgu]; exact this.symm
            · exact mem_univ _
          · rw [mem_coe, mem_filter] at hf hf'
            funext x
            rcases eq_or_ne x w with rfl | hxw
            · exact h
            have e := congrFun (hf.2.trans hf'.2.symm) x
            simpa [Function.update_of_ne hxw] using e
      refine ⟨insert w A, insert i E, mem_insert_of_mem hu0, by rw [card_insert_of_notMem hwA, hA], fun k hk => ?_, ?_, ?_⟩
      · rcases mem_insert.1 hk with rfl | hk
        · exact hend
        · exact ⟨mem_insert_of_mem (hE k hk).1, mem_insert_of_mem (hE k hk).2⟩
      · rw [filter_insert, filter_insert]
        by_cases ha : adj i
        · rw [if_pos ha, if_neg (not_not_intro ha),
            card_insert_of_notMem fun h => hiE (mem_filter.1 h).1]
          omega
        · rw [if_neg ha, if_pos ha, card_insert_of_notMem fun h => hiE (mem_filter.1 h).1]
          omega
      · refine hfib.trans ?_
        refine (Nat.mul_le_mul_left d hcount).trans (le_of_eq ?_)
        rw [filter_insert, filter_insert, hd]
        by_cases ha : adj i
        · rw [if_pos ha, if_pos ha, if_neg (not_not_intro ha),
            card_insert_of_notMem fun h => hiE (mem_filter.1 h).1, pow_succ]
          ring
        · rw [if_neg ha, if_neg ha, if_pos ha,
            card_insert_of_notMem fun h => hiE (mem_filter.1 h).1, pow_succ]
          ring
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨u0⟩
  obtain ⟨A, E, _, hA, _, hk, hcount⟩ := grow (Fintype.card V - 1) (by omega)
  have hAu : A = univ := eq_univ_of_card A (by omega)
  refine ⟨(E.filter adj).card, (E.filter fun i => ¬adj i).card, by omega,
    card_le_card (filter_subset_filter _ (subset_univ _)),
    card_le_card (filter_subset_filter _ (subset_univ _)), le_trans (card_le_card fun f hf => ?_) hcount⟩
  rw [mem_filter] at hf
  rw [hC, mem_filter]
  exact ⟨mem_univ _, fun u hu => absurd (hAu ▸ mem_univ u) hu, hf.2.1, fun i _ ha => hf.2.2 i ha⟩

end BoundedDegree.Local.Core
