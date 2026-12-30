module

public import PerfectCovers.Rigidity.Marks

@[expose] public section

/-! Double marks meeting any fixed vertex have bounded multiplicity. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

open PerfectCovers.Half

variable {m : Fin 3 → G} {i j k : Fin 3} {p q : Cell n} {v : Coord n}

theorem three_labels (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (L : Square n) (b : Coord n → G) (p : Cell n) :
    defect L b p = b (vertex L p i) + b (vertex L p j) + b (vertex L p k) := by
  have he : ({i,j,k} : Finset (Fin 3)) = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    simp [hij,hik,hjk]
  rw [defect,← he,sum_insert (by simp [hij,hik]),sum_insert (by simp [hjk]),
    sum_singleton,add_assoc]

theorem double_defect (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : p ∈ marks L b m i) (hj : p ∈ marks L b m j) :
    defect L b p = -(m i + m j + b (vertex L p k)) := by
  have he := three_labels hij hik hjk L b p
  have h1 := (eq_sub_iff_add_eq.mp (mem_marks.mp hi)).symm
  have h2 := (eq_sub_iff_add_eq.mp (mem_marks.mp hj)).symm
  rw [h1,h2] at he
  apply eq_neg_of_add_eq_zero_left
  apply add_left_cancel (a := defect L b p)
  rw [add_zero]
  exact (by abel : defect L b p + (defect L b p + (m i + m j + b (vertex L p k))) =
    defect L b p + m i + (defect L b p + m j) + b (vertex L p k)).trans he.symm

def multiple (L : Square n) (b : Coord n → G) (m : Fin 3 → G) (v : Coord n)
    (i j : Fin 3) : Finset (Cell n) :=
  (cells L v).filter fun p => i ≠ j ∧ p ∈ marks L b m i ∧ p ∈ marks L b m j

def overmarks (L : Square n) (b : Coord n → G) (m : Fin 3 → G)
    (E : Finset (Coord n)) : Finset (Cell n) :=
  E.biUnion fun v => univ.biUnion fun i => univ.biUnion fun j => multiple L b m v i j

theorem multiple_le (hL : IsLatin L) (r : Regular L b) (m : Fin 3 → G) (v : Coord n)
    (i j : Fin 3) : (multiple L b m v i j).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpv,hij,hpi,hpj⟩ := mem_filter.mp hp
  obtain ⟨hqv,_,hqi,hqj⟩ := mem_filter.mp hq
  have hv := (mem_cells.mp hpv).trans (mem_cells.mp hqv).symm
  have hd : defect L b p = defect L b q := by
    by_cases hi : i = v.1
    · rw [mem_marks.mp hpi,mem_marks.mp hqi,hi,hv]
    by_cases hj : j = v.1
    · rw [mem_marks.mp hpj,mem_marks.mp hqj,hj,hv]
    rw [double_defect hij hi hj hpi hpj,double_defect hij hi hj hqi hqj,hv]
  have hi := hd
  rw [mem_marks.mp hpi,mem_marks.mp hqi] at hi
  rw [mem_marks.mp hpj,mem_marks.mp hqj] at hd
  exact pair_unique hL hij (label_inj r (sub_left_inj.mp hi)) (label_inj r (sub_left_inj.mp hd))

theorem overmarks_card (hL : IsLatin L) (r : Regular L b) (m : Fin 3 → G)
    (E : Finset (Coord n)) : (overmarks L b m E).card ≤ E.card * 9 := by
  unfold overmarks
  apply card_biUnion_le_card_mul
  intro v _
  refine le_trans (card_biUnion_le_card_mul _ _ 3 ?_) (by simp)
  intro i _
  exact le_trans (card_biUnion_le_card_mul _ _ 1 (fun j _ => multiple_le hL r m v i j))
    (by simp)

def retained (L : Square n) (b : Coord n → G) (m : Fin 3 → G) (E : Finset (Coord n))
    (i : Fin 3) : Finset (Cell n) :=
  marks L b m i \ (overlaps L E ∪ overmarks L b m E)

theorem retained_mark (hp : p ∈ retained L b m E i) : p ∈ marks L b m i :=
  (mem_sdiff.mp hp).1

theorem retained_bounds (d : Data L a E C δ) (r : Regular L b) (m : Fin 3 → G)
    (i : Fin 3) : 99*n ≤ 100*(retained L b m E i).card ∧ (retained L b m E i).card ≤ n := by
  refine ⟨?_,(card_le_card sdiff_subset).trans (marks_upper d.latin r m i)⟩
  have h := marks_lower d.latin r d.order m i
  have h1 := (card_union_le (overlaps L E) (overmarks L b m E)).trans
    (Nat.add_le_add (overlaps_card d) ((overmarks_card d.latin r m E).trans
      (Nat.mul_le_mul_right _ d.bound)))
  have h2 : (marks L b m i).card ≤
      (retained L b m E i).card + (overlaps L E ∪ overmarks L b m E).card :=
    card_le_card_sdiff_add_card
  have h3 := d.sparse
  omega

theorem retained_unique (hp : p ∈ retained L b m E i) (hq : p ∈ retained L b m E j)
    (hv : v ∈ E) (hpv : p ∈ cells L v) : i = j := by
  by_contra he
  apply (mem_sdiff.mp hp).2
  exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_biUnion.mpr ⟨i,mem_univ _,
    mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr
      ⟨hpv,he,retained_mark hp,retained_mark hq⟩⟩⟩⟩)

theorem retained_defect (u : Majorities L a E δ μ)
    (hp : p ∈ retained L (a-μ) m E i) (hv : v ∈ E) (hpv : p ∈ cells L v) :
    defect L (a-μ) p = defect L a p - μ v := by
  apply defect_single u hpv
  intro hc
  exact (mem_sdiff.mp hp).2 (mem_union_left _ (mem_biUnion.mpr ⟨v,hv,hc⟩))

end

end PerfectCovers.Rigidity
