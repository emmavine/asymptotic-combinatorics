module

public import NearTransversals.Reduction

@[expose] public section

/-! A fiber of the map forgetting the order contains exactly a factorial of words. -/

namespace NearTransversals

open Finset Function
open scoped Classical

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

def unordered (f : Fin k → X) := univ.image f

theorem unordered_card (f : Fin k → X) : (unordered f).card = k ↔ Injective f := by
  simpa only [unordered,card_univ,Fintype.card_fin,coe_univ,Set.injOn_univ] using
    (card_image_iff (s := univ) (f := f))

theorem ordering_count (S : Finset X) (hS : S.card = k) :
    (univ.filter (fun f : Fin k → X => unordered f = S)).card = k.factorial := by
  let e : Fin k ≃ S := Fintype.equivOfCardEq (by simp [hS])
  let take := fun (p : Fin k ≃ S) (i : Fin k) => (p i).val
  have ht : Injective take := by
    intro p q hp
    exact Equiv.ext fun i => Subtype.ext (congrFun hp i)
  have he : univ.filter (fun f : Fin k → X => unordered f = S) = univ.image take := by
    ext f
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hf
      let g : Fin k → S := fun i => ⟨f i, by rw [← hf]; exact mem_image_of_mem f (mem_univ i)⟩
      have hb : Bijective g := by
        have hi := (unordered_card f).mp ((congrArg Finset.card hf).trans hS)
        refine ⟨fun i j h => hi (congrArg Subtype.val h),?_⟩
        intro x
        obtain ⟨i,_,hi⟩ := mem_image.mp (show x.val ∈ unordered f by rw [hf]; exact x.property)
        exact ⟨i,Subtype.ext hi⟩
      exact ⟨Equiv.ofBijective g hb,rfl⟩
    · rintro ⟨p,rfl⟩
      ext x
      simp only [unordered,mem_image,mem_univ,true_and,take]
      constructor
      · rintro ⟨i,rfl⟩
        exact (p i).property
      · intro hx
        obtain ⟨i,hi⟩ := p.surjective ⟨x,hx⟩
        exact ⟨i,congrArg Subtype.val hi⟩
  rw [he,card_image_of_injective _ ht,card_univ,Fintype.card_equiv e,Fintype.card_fin]

theorem ordering_sum {M : Type*} [CommSemiring M] (p : X → M) (C : Finset (Finset X))
    (hc : ∀ S ∈ C, S.card = k) :
    (∑ f : Fin k → X with unordered f ∈ C, ∏ i, p (f i)) =
      (k.factorial:M) * ∑ S ∈ C, ∏ x ∈ S, p x := by
  rw [← sum_fiberwise_eq_sum_filter univ C unordered (fun f : Fin k → X => ∏ i, p (f i)),mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have he (f : Fin k → X) (hf : f ∈ univ.filter (fun f => unordered f = S)) :
      ∏ i, p (f i) = ∏ x ∈ S, p x := by
    have hh := (mem_filter.mp hf).2
    have hi := (unordered_card f).mp ((congrArg Finset.card hh).trans (hc S hS))
    rw [← hh,unordered,prod_image hi.injOn]
  rw [sum_congr rfl he,sum_const,ordering_count _ (hc S hS),nsmul_eq_mul]

end

end NearTransversals
