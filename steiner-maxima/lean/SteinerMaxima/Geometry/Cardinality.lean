module

public import SteinerMaxima.Geometry.Alphabet

@[expose] public section

/-! The two differences of the systems have equal size. -/

namespace SteinerMaxima.Geometry

open Finset SteinerMatchings
open scoped BigOperators Classical

noncomputable section

variable {d n p r : ℕ} {o : Bool} {E F : System n}
  {x y : Fin n → Fin r → ZMod p}

theorem design_size (hd : 1 ≤ d) (he : IsDesign d E) :
    E.card*d = n.choose (d-1) := by
  let T := (univ : Finset (Fin n)).powersetCard (d-1)
  have hc (A) (hA : A ∈ T) : A.card+1 = d := by
    rw [(mem_powersetCard.mp hA).2,Nat.sub_add_cancel hd]
  have h1 (A) (hA : A ∈ T) : ∑ B ∈ E, (if A ⊆ B then 1 else 0) = (1:ℕ) := by
    rw [← sum_filter]
    simpa using he.2 A (hc A hA)
  have h2 (B) (hB : B ∈ E) : ∑ A ∈ T, (if A ⊆ B then 1 else 0) = d := by
    have hh : T.filter (fun A => A ⊆ B) = B.powersetCard (d-1) := by
      ext A
      simp only [T,mem_filter,mem_powersetCard,subset_univ,true_and,and_comm]
    rw [← sum_filter,hh,sum_const,smul_eq_mul,mul_one,card_powersetCard,he.1 _ hB,
      Nat.choose_symm hd,Nat.choose_one_right]
  have hh := sum_congr (s₁ := T) rfl h1
  rw [sum_comm,sum_congr rfl h2,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hh
  simpa only [T,card_powersetCard,card_univ,Fintype.card_fin] using hh

theorem difference_size (hd : 1 ≤ d) (he : IsDesign d E) (hf : IsDesign d F) :
    (E \ F).card = (F \ E).card := by
  have hh : E.card = F.card :=
    Nat.eq_of_mul_eq_mul_right hd ((design_size hd he).trans (design_size hd hf).symm)
  have h1 := card_sdiff_add_card E F
  have h2 := card_sdiff_add_card F E
  rw [union_comm] at h2
  omega

theorem equal_or_pos (hd : 1 ≤ d) (he : IsDesign d E) (hf : IsDesign d F) :
    E = F ∨ 0 < (E \ F).card := by
  rcases Nat.eq_zero_or_pos (E \ F).card with hh|hh
  · have hh' : (F \ E).card = 0 := (difference_size hd he hf).symm.trans hh
    exact .inl (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hh))
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hh')))
  · exact .inr hh

/-- The actual set whose cardinal is the number of classes. -/
def full (d : ℕ) (E : System n) := matchings E ∅ (n/d)

variable {M : System n} {B : Finset (Fin n)}

theorem full_iff : M ∈ full d E ↔ (M ⊆ E ∧ M.card = n/d) ∧ Compatible ∅ M :=
  mem_matchings

theorem full_union (hdiv : d ∣ n) (he : IsDesign d E) (hm : M ∈ full d E) :
    M.biUnion id = univ := by
  obtain ⟨⟨hs,hc⟩,hp⟩ := full_iff.mp hm
  have hh : Set.PairwiseDisjoint (M : Set (Finset (Fin n))) id :=
    fun B hB C hC hne => hp.2 B hB C hC hne
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_biUnion hh]
  simp only [id_eq]
  rw [sum_congr rfl (g := fun _ => d) (fun B hB => he.1 B (hs hB)),
    sum_const,smul_eq_mul,hc,card_univ,Fintype.card_fin,Nat.div_mul_cancel hdiv]

theorem full_sum (hn : 10 ≤ n) (hf : Family d p r n o) (hx : Coordinates o x)
    (he : IsDesign d E) (hm : M ∈ full d E) :
    ∑ B ∈ M, ∑ i ∈ B, x i = 0 := by
  have hh : Set.PairwiseDisjoint (M : Set (Finset (Fin n))) id :=
    fun B hB C hC hne => (full_iff.mp hm).2.2 B hB C hC hne
  exact (sum_biUnion (f := x) hh).symm.trans (by
    rw [full_union (hf.dvd hn) he hm,hx.total hf hn])

theorem another_error (hn : 10 ≤ n) (hf : Family d p r n o) (hx : Coordinates o x)
    (he : IsDesign d E) (hm : M ∈ full d E) (hB : B ∈ M) (hb : B ∈ E \ blocks d x) :
    ∃ C ∈ E \ blocks d x, C ∈ M ∧ C ≠ B := by
  have hs := (full_iff.mp hm).1.1
  by_contra! h
  have hz : ∑ C ∈ M.erase B, ∑ i ∈ C, x i = 0 := by
    refine sum_eq_zero fun C hC => ?_
    obtain ⟨hne,hcm⟩ := mem_erase.mp hC
    have hc : C ∈ blocks d x := by
      by_contra hc
      exact hne (h C (mem_sdiff.mpr ⟨hs hcm,hc⟩) hcm)
    exact (block_iff.mp hc).2
  have hh := full_sum hn hf hx he hm
  rw [← add_sum_erase _ _ hB,hz,add_zero] at hh
  exact (mem_sdiff.mp hb).2 (block_iff.mpr ⟨he.1 _ (hs hB),hh⟩)

end

end SteinerMaxima.Geometry
