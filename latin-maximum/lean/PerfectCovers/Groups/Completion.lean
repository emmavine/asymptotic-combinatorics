module

public import PerfectCovers.Groups.Near
public import PerfectCovers.Upper.Deletion

@[expose] public section

/-! Every near transversal of an admissible table extends uniquely to a perfect one. -/

namespace PerfectCovers.Groups

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n : ℕ} {A : Square n} {T : Finset (Cell n)} {G : Type} [AddCommGroup G]

theorem missing_label (hn : 0 < n) (ht : T.card = n-1) (f : Cell n → Fin n)
    (hf : (T.image f).card = T.card) (a : Fin n ≃ G) (ha : ∑ x, a x = 0) :
    ∃ x ∉ T.image f, ∑ p ∈ T, a (f p) = -a x := by
  have hc : (T.image f)ᶜ.card = 1 := by
    rw [card_compl,Fintype.card_fin,hf,ht]
    omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  refine ⟨x,mem_compl.mp (by rw [hx]; exact mem_singleton_self _),?_⟩
  have hs := sum_add_sum_compl (T.image f) a
  rw [hx,sum_singleton,sum_image (card_image_iff.mp hf),ha] at hs
  exact eq_neg_of_add_eq_zero_left hs

theorem extend_near (hn : 0 < n) (ha : Admissible A) (ht : T ∈ transversals A (n-1)) :
    ∃ p ∉ T, insert p T ∈ transversals A n := by
  obtain ⟨H,hH,a,b,c,hc,hs⟩ := ha
  let _ : AddCommGroup H := hH
  obtain ⟨hT,hx,hy,hz⟩ := mem_transversals.mp ht
  obtain ⟨i,hi,hu⟩ := missing_label hn hT Prod.fst hx a hs
  obtain ⟨j,hj,hv⟩ := missing_label hn hT Prod.snd hy b ((same_sum b a).trans hs)
  obtain ⟨k,hk,hw⟩ := missing_label hn hT (fun p => A p.1 p.2) hz c ((same_sum c a).trans hs)
  have he : ∑ p ∈ T, c (A p.1 p.2) = (∑ p ∈ T, a p.1) + ∑ p ∈ T, b p.2 := by
    simp only [hc,sum_add_distrib]
  rw [hu,hv,hw,← neg_add] at he
  have hcell : A i j = k := c.injective ((hc i j).trans (neg_injective he).symm)
  have hnot : (i,j) ∉ T := fun h => hi (mem_image.mpr ⟨(i,j),h,rfl⟩)
  refine ⟨(i,j),hnot,mem_transversals.mpr ?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem hnot,hT,Nat.sub_add_cancel hn]
  · rw [image_insert,card_insert_of_notMem hi,hx,card_insert_of_notMem hnot]
  · rw [image_insert,card_insert_of_notMem hj,hy,card_insert_of_notMem hnot]
  · rw [image_insert,hcell,card_insert_of_notMem hk,hz,card_insert_of_notMem hnot]

theorem exact_deletion : ExactDeletion := by
  intro n hn A ha
  refine le_antisymm (Upper.latin_deletion n A) ?_
  let D : Finset (Σ _ : Finset (Cell n), Cell n) := (transversals A n).sigma fun S => S
  let f (z : Σ _ : Finset (Cell n), Cell n) := z.1.erase z.2
  have hh : transversals A (n-1) ⊆ D.image f := by
    intro T ht
    obtain ⟨p,hp,he⟩ := extend_near hn ha ht
    exact mem_image.mpr ⟨⟨insert p T,p⟩,mem_sigma.mpr ⟨he,mem_insert_self _ _⟩,
      erase_insert hp⟩
  have hd : D.card = n * count A n := by
    have hc (T) (ht : T ∈ transversals A n) : T.card = n := (mem_transversals.mp ht).1
    unfold D count
    rw [card_sigma,sum_congr rfl hc,sum_const,smul_eq_mul,Nat.mul_comm]
  exact ((card_le_card hh).trans card_image_le).trans_eq hd

end

end PerfectCovers.Groups
