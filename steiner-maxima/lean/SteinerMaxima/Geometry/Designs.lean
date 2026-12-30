module

public import SteinerMaxima.Geometry.Alphabet

@[expose] public section

/-! The unique completion of a set of codimension one is the negative of its sum. -/

namespace SteinerMaxima.Geometry

open Finset SteinerMatchings
open scoped BigOperators Classical

noncomputable section

variable {d n p r : ℕ} {o : Bool} {E F : System n}
  {x y : Fin n → Fin r → ZMod p}

variable {A B : Finset (Fin n)}

theorem binary_pair {a b : Fin r → ZMod 2} (he : a+b = 0) : a = b := by
  have hh : b+b = 0 := by rw [← two_nsmul,exponent]
  exact add_right_cancel (he.trans hh.symm)

theorem no_zero (hx : Coordinates true x) (i : Fin n) : x i ≠ 0 :=
  ((hx.2 _).mp ⟨i,rfl⟩).resolve_left (by decide)

theorem allowed (hf : Family d p r n o) (hx : Coordinates o x) (hc : A.card+1=d) :
    o = false ∨ -(∑ i ∈ A, x i) ≠ 0 := by
  rcases hf with ⟨_,_,_,rfl⟩|⟨rfl,rfl,_,_,rfl⟩|⟨_,_,_,rfl⟩
  · exact .inl rfl
  · right
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (show A.card = 2 by omega)
    rw [sum_pair hij,neg_ne_zero]
    exact fun h => hij (hx.1 (binary_pair h))
  · exact .inl rfl

theorem avoids (hf : Family d p r n o) (hx : Coordinates o x) (hc : A.card+1=d)
    {i : Fin n} (hi : i ∈ A) : x i + ∑ j ∈ A, x j ≠ 0 := by
  have hr := card_erase_add_one hi
  rw [← add_sum_erase _ _ hi,← add_assoc]
  intro he
  rcases hf with ⟨rfl,rfl,_,rfl⟩|⟨rfl,rfl,_,_,rfl⟩|⟨rfl,rfl,_,rfl⟩
  · obtain ⟨j,hj⟩ := card_eq_one.mp (show (A.erase i).card = 1 by omega)
    rw [hj,sum_singleton] at he
    have hu : (x i+x i)+x i = 0 := by
      have hh := exponent (x i)
      change (2+1:ℕ) • x i = 0 at hh
      rwa [add_smul,two_nsmul,one_smul] at hh
    have hji := hx.1 (add_left_cancel (he.trans hu.symm))
    exact (mem_erase.mp (show j ∈ A.erase i by rw [hj]; simp)).1 hji
  · obtain ⟨j,hj⟩ := card_eq_one.mp (show (A.erase i).card = 1 by omega)
    rw [hj,sum_singleton,← two_nsmul,exponent,zero_add] at he
    exact no_zero hx j he
  · obtain ⟨j,k,hjk,hjk'⟩ := card_eq_two.mp (show (A.erase i).card = 2 by omega)
    rw [hjk',sum_pair hjk,← two_nsmul,exponent,zero_add] at he
    exact hjk (hx.1 (binary_pair he))

theorem extra (hs : A ⊆ B) (hc : A.card+1 = B.card) :
    ∃ t, t ∉ A ∧ B = insert t A := by
  have h1 : (B \ A).card = 1 := by rw [card_sdiff_of_subset hs]; omega
  obtain ⟨t,ht⟩ := card_eq_one.mp h1
  have hh : t ∈ B \ A := by rw [ht]; simp
  refine ⟨t,(mem_sdiff.mp hh).2,?_⟩
  rw [← singleton_union,← ht,union_comm,union_sdiff_of_subset hs]

theorem designs : Designs := by
  intro b m q k u hf E hE
  obtain ⟨a,ha,rfl⟩ := hE
  refine ⟨fun B hB => (block_iff.mp hB).1,?_⟩
  intro S hs
  obtain ⟨i,hi⟩ := (ha.2 _).mpr (allowed hf ha hs)
  have he : a i + ∑ j ∈ S, a j = 0 := by rw [hi,neg_add_cancel]
  have hnot : i ∉ S := fun h => avoids hf ha hs h he
  refine card_eq_one.mpr ⟨insert i S,?_⟩
  ext B
  rw [mem_filter,block_iff,mem_singleton]
  constructor
  · rintro ⟨⟨hc,hsum⟩,hsub⟩
    obtain ⟨j,hj,hB⟩ := extra hsub (hs.trans hc.symm)
    rw [hB,sum_insert hj] at hsum
    rw [hB,ha.1 (add_right_cancel (hsum.trans he.symm))]
  · rintro rfl
    exact ⟨⟨by rw [card_insert_of_notMem hnot,hs],by rw [sum_insert hnot,he]⟩,
      subset_insert _ _⟩

end

end SteinerMaxima.Geometry
