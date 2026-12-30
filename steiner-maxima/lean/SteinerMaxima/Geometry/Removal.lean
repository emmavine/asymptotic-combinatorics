module

public import SteinerMaxima.Geometry.Incidence

@[expose] public section

/-! Removing marked blocks and extending matchings that avoid a required block. -/

namespace SteinerMaxima.Geometry

open Finset SteinerMatchings
open scoped BigOperators Classical

noncomputable section

variable {d n p r : ℕ} {o : Bool} {E F : System n}
  {x y : Fin n → Fin r → ZMod p}

variable {M : System n} {B C : Finset (Fin n)}

theorem omitted (h : Sizes d n) (he : IsDesign d E) (hb : B ∈ E)
    (hm : M ∈ matchings E B (n/d-1)) : B ∉ M := by
  intro hB
  have hh : B = ∅ := disjoint_self.mp ((mem_matchings.mp hm).2.1 B hB)
  have hc := he.1 B hb
  rw [hh,card_empty] at hc
  have := h.lower
  omega

theorem extend_le (h : Sizes d n) (he : IsDesign d E) (hb : B ∈ E) :
    count E B (n/d-1) ≤ ((full d E).filter fun M => B ∈ M).card := by
  apply card_le_card_of_injOn (insert B)
  · intro M hm
    obtain ⟨⟨hs,hc⟩,hp⟩ := mem_matchings.mp hm
    refine mem_filter.mpr ⟨full_iff.mpr ⟨⟨insert_subset hb hs,?_⟩,
      (fun _ _ => disjoint_empty_right _),?_⟩,mem_insert_self _ _⟩
    · rw [card_insert_of_notMem (omitted h he hb hm),hc]
      have := h.two
      omega
    · intro X hX Y hY hne
      rcases mem_insert.mp hX with rfl|hx <;> rcases mem_insert.mp hY with rfl|hy
      · exact (hne rfl).elim
      · exact (hp.1 Y hy).symm
      · exact hp.1 X hx
      · exact hp.2 X hx Y hy hne
  · intro M hm N hn heq
    have hh := congrArg (fun A : System n => A.erase B) heq
    simpa only [erase_insert (omitted h he hb hm),erase_insert (omitted h he hb hn)] using hh

theorem pair_le (he : IsDesign d E) (hbc : C ≠ B) :
    ((full d E).filter fun M => B ∈ M ∧ C ∈ M ∧ C ≠ B).card ≤
      count E (B ∪ C) (n/d-2) := by
  let T := (full d E).filter fun M => B ∈ M ∧ C ∈ M ∧ C ≠ B
  have hs {M} (hm : M ∈ T) : ({B,C} : System n) ⊆ M := by
    obtain ⟨_,hB,hC,_⟩ := mem_filter.mp hm
    exact insert_subset hB (singleton_subset_iff.mpr hC)
  apply card_le_card_of_injOn (fun M => M \ ({B,C} : System n))
  · intro M hm
    obtain ⟨hm',hB,hC,_⟩ := mem_filter.mp hm
    obtain ⟨⟨hu,hc⟩,hp⟩ := full_iff.mp hm'
    refine mem_matchings.mpr ⟨⟨sdiff_subset.trans hu,?_⟩,?_,?_⟩
    · rw [card_sdiff_of_subset (hs hm),hc,card_pair (Ne.symm hbc)]
    · intro X hX
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hX
      have hh : X ≠ B ∧ X ≠ C := by simpa using hx'
      exact disjoint_union_right.mpr ⟨hp.2 X hx B hB hh.1,hp.2 X hx C hC hh.2⟩
    · intro X hX Y hY hne
      exact hp.2 X (mem_sdiff.mp hX).1 Y (mem_sdiff.mp hY).1 hne
  · intro M hm N hn heq
    have hh := congrArg (fun A : System n => ({B,C} : System n) ∪ A) heq
    simpa only [union_sdiff_of_subset (hs hm),union_sdiff_of_subset (hs hn)] using hh

theorem hit_lower (h : Sizes d n) (he : IsDesign d E) (hd : Single d E) (hb : B ∈ E) :
    (n:ℝ)*oneCost d n/10 ≤ ∑ M ∈ full d E, hit B M := by
  unfold hit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact (hd B hb).trans (Nat.cast_le.mpr (extend_le h he hb))

theorem pair_upper (h : Sizes d n) (he : IsDesign d E) (hd : Double d n)
    (B C : Finset (Fin n)) :
    ∑ M ∈ full d E, pair B C M ≤ 1000000*n*twoCost d n := by
  let T := (full d E).filter fun M => B ∈ M ∧ C ∈ M ∧ C ≠ B
  unfold pair
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (T.card:ℝ) ≤ _
  by_cases ht : T.Nonempty
  · obtain ⟨M,hm⟩ := ht
    obtain ⟨hm,hB,hC,hne⟩ := mem_filter.mp hm
    obtain ⟨⟨hs,_⟩,hp⟩ := full_iff.mp hm
    have hc : (B ∪ C).card = 2*d := by
      rw [card_union_of_disjoint (hp.2 B hB C hC hne.symm),he.1 _ (hs hB),he.1 _ (hs hC)]
      omega
    exact (Nat.cast_le.mpr (pair_le he hne)).trans (hd E he _ hc)
  · rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero]
    have hh : 0 < twoCost d n := mainTerm_pos h.range h.second.le
    positivity

end

end SteinerMaxima.Geometry
