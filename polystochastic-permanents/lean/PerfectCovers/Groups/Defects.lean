module

public import PerfectCovers.Groups.Algebra

@[expose] public section

/-! The sum of label defects detects nonadmissibility and forbids single edits. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n : ℕ} {L A : Square n} {T : Finset (Cell n)} {G : Type} [AddCommGroup G]

theorem mem_editSet {p : Cell n} : p ∈ editSet L A ↔ L p.1 p.2 ≠ A p.1 p.2 := by
  simp [editSet]

theorem editSet_comm (L A : Square n) : editSet L A = editSet A L := by
  ext p
  rw [mem_editSet,mem_editSet,ne_comm]

theorem editDistance_comm (L A : Square n) : editDistance L A = editDistance A L :=
  congrArg Finset.card (editSet_comm L A)

namespace Groups

def defect (a b c : Fin n ≃ G) (L : Square n) (p : Cell n) :=
  a p.1 + b p.2 - c (L p.1 p.2)

theorem sum_labels (hT : T.card = n) (f : Cell n → Fin n)
    (hf : (T.image f).card = T.card) (a : Fin n ≃ G) :
    ∑ p ∈ T, a (f p) = ∑ i, a i := by
  have he : T.image f = univ := eq_univ_of_card _ ((hf.trans hT).trans (Fintype.card_fin _).symm)
  rw [← sum_image (card_image_iff.mp hf),he]

theorem sum_defect (a b c : Fin n ≃ G) (ht : T ∈ transversals L n) :
    ∑ p ∈ T, defect a b c L p = ∑ i, a i := by
  obtain ⟨hT,hx,hy,hz⟩ := mem_transversals.mp ht
  unfold defect
  rw [sum_sub_distrib,sum_add_distrib,sum_labels hT Prod.fst hx a,
    sum_labels hT Prod.snd hy b,sum_labels hT (fun p => L p.1 p.2) hz c,same_sum c b,
    add_sub_cancel_right]

theorem defect_zero (a b c : Fin n ≃ G) (h : ∀ i j, c (A i j) = a i + b j)
    (L : Square n) (p : Cell n) : defect a b c L p = 0 ↔ p ∉ editSet L A := by
  rw [defect,sub_eq_zero,← h,c.injective.eq_iff,mem_editSet,not_ne_iff,eq_comm]

theorem no_single_hit (hA : Admissible A) (ht : T ∈ transversals L n) :
    (editSet L A ∩ T).card ≠ 1 := by
  intro he
  obtain ⟨p,hp⟩ := card_eq_one.mp he
  obtain ⟨hD,hT⟩ := mem_inter.mp (show p ∈ editSet L A ∩ T by rw [hp]; simp)
  obtain ⟨H,hH,a,b,c,hc,hs⟩ := hA
  let _ : AddCommGroup H := hH
  have hh := (sum_defect a b c ht).trans hs
  rw [sum_eq_single_of_mem p hT] at hh
  · exact (defect_zero a b c hc L p).mp hh hD
  · intro q hq hne
    refine (defect_zero a b c hc L q).mpr ?_
    intro hq'
    exact hne (mem_singleton.mp (hp ▸ (mem_inter.mpr ⟨hq',hq⟩ : q ∈ editSet L A ∩ T)))

end Groups

theorem Isotope.admissible_of_count_pos (ha : Isotope A) (h : 0 < count A n) :
    Admissible A := by
  obtain ⟨T,ht⟩ := card_pos.mp h
  obtain ⟨H,hH,a,b,c,hc⟩ := ha
  let _ : AddCommGroup H := hH
  refine ⟨H,hH,a,b,c,hc,?_⟩
  rw [← Groups.sum_defect a b c ht]
  exact sum_eq_zero fun p _ => (Groups.defect_zero a b c hc A p).mpr (by simp [mem_editSet])

theorem Isotope.count_eq_zero_of_not_admissible (ha : Isotope A) (h : ¬ Admissible A) :
    count A n = 0 :=
  Nat.eq_zero_of_not_pos fun hp => h (ha.admissible_of_count_pos hp)

end

end PerfectCovers
