module

public import PerfectCovers.LocalLaw.Statement
public import PerfectCovers.Rigidity.Intersection

@[expose] public section

/-! Overcount from intersecting exceptional stars, using only two-coordinate injectivity. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

theorem ord_add (L : Square n) (E : Finset (Coord n)) (w : Coord n) :
    ordinary L (insert w E) = ordinary L E \ cells L w := by
  ext p
  rw [mem_sdiff,mem_ordinary,mem_ordinary,mem_cells]
  constructor
  · intro hm
    exact ⟨fun i h => hm i (mem_insert_of_mem h),
      fun h => hm w.1 (mem_insert.mpr (.inl h))⟩
  · rintro ⟨hm,he⟩ i hi
    rcases mem_insert.mp hi with h|h
    · have h' : i = w.1 := congrArg Prod.fst h
      rw [h'] at h
      exact he h
    · exact hm i h

theorem double_hit (hL : IsLatin L) {E : Finset (Coord n)} {w : Coord n} (hw : w ∉ E) :
    (cells L w \ ordinary L E).card ≤ E.card := by
  apply le_trans _ (conflicts_card (E := E) hL w)
  apply card_le_card
  intro p hp
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨t,ht,hc⟩ := outside_star hb
  have hn : t ≠ w := fun he => hw (he ▸ ht)
  exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨hn,ht⟩,mem_inter.mpr ⟨ha,hc⟩⟩

theorem overlap_bound (hL : IsLatin L) (D : Cell n → ℂ) (hD : ∀ p, ‖D p‖ ≤ 2)
    (E : Finset (Coord n)) :
    ‖(∑ p, D p) - (∑ w ∈ E, ∑ p ∈ cells L w, D p) - ∑ p ∈ ordinary L E, D p‖ ≤
      2*(E.card:ℝ)^2 := by
  induction E using Finset.induction_on with
  | empty => simp [ordinary]
  | @insert w E hw ih =>
    let S := cells L w
    let T := ordinary L E
    have hh : (∑ p ∈ S, D p) + (∑ p ∈ T \ S, D p) =
        (∑ p ∈ T, D p) + ∑ p ∈ S \ T, D p := by
      have ha : S ∪ (T \ S) = T ∪ (S \ T) := by
        ext p
        simp only [mem_union,mem_sdiff]
        tauto
      rw [← sum_union (by exact disjoint_sdiff_self_right : Disjoint S (T \ S)),
        ← sum_union (by exact disjoint_sdiff_self_right : Disjoint T (S \ T)), ha]
    have hs : ‖∑ p ∈ S \ T, D p‖ ≤ 2*E.card := by
      refine (norm_sum_le _ _).trans ((sum_le_sum (fun p _ => hD p)).trans ?_)
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast double_hit hL hw) (by norm_num)
    rw [sum_insert hw,ord_add,card_insert_of_notMem hw,Nat.cast_succ]
    have he (a b : ℂ) :
        a - ((∑ p ∈ S, D p) + b) - (∑ p ∈ T \ S, D p) =
          (a-b-(∑ p ∈ T, D p)) - ∑ p ∈ S \ T, D p := by linear_combination -hh
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add ih hs).trans ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) E.card]

end Local

end

end PerfectCovers
