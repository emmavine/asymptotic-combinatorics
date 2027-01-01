module

public import SpectralFactors.Flow.Spots

@[expose] public section

/-! Saturated integral assignments via the finite marriage theorem. -/

namespace SpectralFactors.Flow

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {J : Edges V} {U S : Finset V} {f : V → ℤ}

lemma Feasible.nonneg (hf : Feasible J U f) {x : V} (hx : x ∈ U) : 0 ≤ f x := by
  have hh := hf.2 {x} (singleton_subset_iff.mpr hx)
  rw [sum_singleton] at hh
  exact le_trans (Int.natCast_nonneg _) hh

lemma Feasible.sum_cast (hf : Feasible J U f) (hs : S ⊆ U) :
    ((∑ x ∈ S, (f x).toNat : ℕ) : ℤ) = ∑ x ∈ S, f x := by
  rw [Nat.cast_sum]
  exact sum_congr rfl fun _ hx => Int.toNat_of_nonneg (hf.nonneg (hs hx))

lemma Feasible.placement (hu : Carried J U) (hf : Feasible J U f) :
    ∃ w : ↥J → V × ℕ, Function.Injective w ∧
      ∀ e, w e ∈ spots (fun x => (f x).toNat) e.val := by
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  apply hall_bound hu
  intro S hs
  have hi := hf.2 S hs
  rw [← hf.sum_cast hs] at hi
  exact_mod_cast hi

/-- Count each fibre of an injective placement by saturating the slots. -/
lemma fibre_count {n : V → ℕ} {w : ↥J → V × ℕ}
    (hu : Carried J U) (ht : (∑ x ∈ U, n x) = J.card)
    (hi : Function.Injective w) (hm : ∀ e, w e ∈ spots n e.val)
    {x : V} (hx : x ∈ U) : (univ.filter fun e => (w e).1 = x).card = n x := by
  have hall : univ.image w = spots n U := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨e,_,rfl⟩ := mem_image.mp hp
      obtain ⟨he,hk⟩ := mem_spots.mp (hm e)
      exact mem_spots.mpr ⟨hu _ e.property he,hk⟩
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_coe, card_spots, ht]
  have h : (univ.filter fun e => (w e).1 = x).image w = spotsAt n x := by
    ext p
    constructor
    · intro hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      have heq := (mem_filter.mp he).2
      exact mem_spotsAt.mpr ⟨heq,heq ▸ (mem_spots.mp (hm e)).2⟩
    intro hp
    obtain ⟨heq,hlt⟩ := mem_spotsAt.mp hp
    have hu' : p ∈ univ.image w := by
      rw [hall,mem_spots,heq]
      exact ⟨hx,hlt⟩
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu'
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,heq⟩,rfl⟩
  simpa only [card_image_of_injective _ hi, card_spotsAt] using congrArg card h

theorem assignment : AssignmentStep := by
  intro V J U f hu hf
  obtain ⟨w,hi,hm⟩ := hf.placement hu
  refine ⟨fun e => (w e).1,fun e => (mem_spots.mp (hm e)).1,?_⟩
  intro x hx
  have ht : (∑ x ∈ U, (f x).toNat) = J.card := by
    exact_mod_cast (hf.sum_cast (Subset.refl U)).trans hf.1
  rw [fibre_count hu ht hi hm hx, Int.toNat_of_nonneg (hf.nonneg hx)]
end

end SpectralFactors.Flow
