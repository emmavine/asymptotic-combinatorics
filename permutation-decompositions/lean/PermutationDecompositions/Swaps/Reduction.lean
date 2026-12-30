module

public import PermutationDecompositions.Statement

@[expose] public section

/-! Two families of transposition graphs as special cases of small supports. -/

namespace PermutationDecompositions.Swaps

open Finset Equiv Equiv.Perm
open scoped Classical

variable {n : ℕ}

private theorem of_swaps (T : Finset (Perm (Fin n)))
    (hs : ∀ t ∈ T, t.IsSwap)
    (hg : Subgroup.closure (↑T : Set (Perm (Fin n))) = ⊤)
    (hi : ∀ i, 6804 * (T.filter fun t => t i ≠ i).card ≤ T.card) :
    Sparse 2 (MonoidHom.id (Perm (Fin n))) T where
  faithful := Function.injective_id
  large := fun g _ => ⟨g, rfl⟩
  one := by
    intro h
    have := card_support_eq_two.mpr (hs _ h)
    simp at this
  inverse := by
    intro t ht
    obtain ⟨a, b, _, rfl⟩ := hs t ht
    rwa [swap_inv]
  generates := hg
  size := fun t ht => (card_support_eq_two.mpr (hs t ht)).le
  incidence := hi

theorem incidence_all (i : Fin n) :
    ((allSwaps n).filter fun t => t i ≠ i).card = n - 1 := by
  have he : ((allSwaps n).filter fun t => t i ≠ i) =
      (univ.erase i).image (swap i) := by
    ext t
    constructor
    · intro h
      obtain ⟨ht, hi⟩ := mem_filter.mp h
      obtain ⟨x, y, hxy, rfl⟩ := (mem_filter.mp ht).2
      rcases (swap_apply_ne_self_iff.mp hi).2 with rfl | rfl
      · exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hxy.symm, mem_univ _⟩, rfl⟩
      · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hxy, mem_univ _⟩, swap_comm _ _⟩
    · intro h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      have hji := (mem_erase.mp hj).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, i, j, hji.symm, rfl⟩,
        swap_apply_ne_self_iff.mpr ⟨hji.symm, .inl rfl⟩⟩
  rw [he, card_image_of_injective _ (swap_injective_of_left i),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem card_all (n : ℕ) : (allSwaps n).card = n.choose 2 := by
  have hd : (allSwaps n).card * 2 = n * (n - 1) := by
    calc
      _ = ∑ t ∈ allSwaps n, t.support.card := by
        symm
        exact sum_const_nat fun t ht => card_support_eq_two.mpr (mem_filter.mp ht).2
      _ = ∑ i : Fin n, ((allSwaps n).filter fun t => t i ≠ i).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun (t : Perm (Fin n)) (i : Fin n) => t i ≠ i)
      _ = n * (n - 1) := by simp [incidence_all]
  rw [Nat.choose_two_right, ← hd, Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem sparse_all (hn : 13608 ≤ n) :
    Sparse 2 (MonoidHom.id (Perm (Fin n))) (allSwaps n) := by
  apply of_swaps (allSwaps n) (fun t ht => (mem_filter.mp ht).2)
  · simpa [allSwaps] using (closure_isSwap (α := Fin n))
  · intro i
    rw [incidence_all, card_all, Nat.choose_two_right]
    have := Nat.mul_le_mul_right (n - 1) hn
    omega

private theorem adjacent_injective (m : ℕ) :
    Function.Injective (fun i : Fin m => swap i.castSucc i.succ) := by
  intro i j h
  have aux (a b : Fin m) (he : swap a.castSucc a.succ = swap b.castSucc b.succ) :
      b.val ≤ a.val := by
    have ha : swap a.castSucc a.succ a.castSucc ≠ a.castSucc := by
      rw [swap_apply_left]
      exact a.castSucc_lt_succ.ne'
    rw [he] at ha
    rcases (swap_apply_ne_self_iff.mp ha).2 with h | h
    · exact (Fin.castSucc_injective _ h).symm.le
    · have he := congrArg Fin.val h
      simp only [Fin.coe_castSucc, Fin.val_succ] at he
      omega
  exact Fin.ext (le_antisymm (aux j i h.symm) (aux i j h))

theorem card_adjacent (n : ℕ) : (adjacentSwaps n).card = n - 1 := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [adjacentSwaps, card_image_of_injective _ (adjacent_injective m)]
    simp

theorem incidence_adjacent (i : Fin (n+1)) :
    ((adjacentSwaps (n+1)).filter fun t => t i ≠ i).card ≤ 2 := by
  let L := univ.filter fun j : Fin n => i = j.castSucc
  let R := univ.filter fun j : Fin n => i = j.succ
  have hl : L.card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    exact Fin.castSucc_injective _ ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hr : R.card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    exact Fin.succ_injective _ ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  rw [adjacentSwaps, filter_image]
  refine card_image_le.trans (le_trans (card_le_card (t := L ∪ R) ?_)
    ((card_union_le L R).trans (Nat.add_le_add hl hr)))
  intro j hj
  rcases (swap_apply_ne_self_iff.mp (mem_filter.mp hj).2).2 with h | h
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _, h⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, h⟩))

theorem sparse_adjacent (hn : 13609 ≤ n) :
    Sparse 2 (MonoidHom.id (Perm (Fin n))) (adjacentSwaps n) := by
  cases n with
  | zero => omega
  | succ m =>
    apply of_swaps
    · intro t ht
      rw [adjacentSwaps] at ht
      obtain ⟨i, -, rfl⟩ := mem_image.mp ht
      exact ⟨i.castSucc, i.succ, i.castSucc_lt_succ.ne, rfl⟩
    · apply Subgroup.closure_eq_top_of_mclosure_eq_top
      simpa [adjacentSwaps] using (mclosure_swap_castSucc_succ m)
    · intro i
      rw [card_adjacent]
      have := incidence_adjacent i
      omega

theorem complete : SmallSupports → CompleteTranspositions := by
  intro h ε hε
  obtain ⟨m, hm⟩ := h 2 le_rfl ε hε
  refine ⟨max m 13608, fun n hn => ?_⟩
  rw [← card_all]
  exact hm n (le_of_max_le_left hn) _ _ _ (sparse_all (le_of_max_le_right hn))

theorem bubble : SmallSupports → BubbleSort := by
  intro h ε hε
  obtain ⟨m, hm⟩ := h 2 le_rfl ε hε
  refine ⟨max m 13609, fun n hn => ?_⟩
  rw [← card_adjacent]
  exact hm n (le_of_max_le_left hn) _ _ _ (sparse_adjacent (le_of_max_le_right hn))

end PermutationDecompositions.Swaps
