module

public import SpectralFactors.Flow.Crossing

@[expose] public section

/-! Recover the edge set by keeping assignments to the first side. -/

namespace SpectralFactors.Flow

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {J K : Edges V} {U A : Finset V} {owner : ↥J → V}

def selected (J : Edges V) (A : Finset V) (owner : ↥J → V) : Edges V :=
  (univ.filter fun e => owner e ∈ A).image Subtype.val

lemma selected_sub (A : Finset V) (owner : ↥J → V) : selected J A owner ⊆ J := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact i.property

lemma mem_selected (A : Finset V) (owner : ↥J → V) (e : ↥J) :
    e.val ∈ selected J A owner ↔ owner e ∈ A := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    have h' : i = e := Subtype.ext he
    exact h' ▸ (mem_filter.mp hi).2
  exact fun h => mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

/-- At each vertex, count assignments by the star on the appropriate side. -/
lemma star_count (hs : Simple J) (hA : cut J A = J)
    (ho : ∀ e, owner e ∈ e.val) (hk : K ⊆ J) (x : V)
    (hc : ∀ e : ↥J, e.val ∈ K ↔ (owner e ∈ A ↔ x ∈ A)) :
    deg K x = (univ.filter fun e => owner e = x).card := by
  have heq : starAt K x = (univ.filter fun e => owner e = x).image Subtype.val := by
    ext e
    constructor
    · intro he
      obtain ⟨he,hx⟩ := mem_star.mp he
      let i : ↥J := ⟨e,hk he⟩
      have hi := same_side_eq hs hA i.property (ho i) hx ((hc i).mp he)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have hix := (mem_filter.mp hi).2
    exact mem_star.mpr ⟨(hc i).mpr (by rw [hix]),hix ▸ ho i⟩
  rw [deg,heq,card_image_of_injective _ Subtype.val_injective]

theorem decode : DecodeStep := by
  intro V J U A g owner hs hA ho
  let K := selected J A owner
  have hk : K ⊆ J := selected_sub A owner
  refine ⟨K,hk,?_⟩
  intro x hx
  have hh := ho.2 x hx
  by_cases ha : x ∈ A
  · have hc : ∀ e : ↥J, e.val ∈ K ↔ (owner e ∈ A ↔ x ∈ A) := by
      intro e
      simp only [K,mem_selected,ha,iff_true]
    rw [star_count hs hA ho.1 hk x hc,hh,demand,if_pos ha]
  have hc : ∀ e : ↥J, e.val ∈ J \ K ↔ (owner e ∈ A ↔ x ∈ A) := by
    intro e
    simp [K,mem_selected,ha]
  have h := deg_sdiff hk x
  rw [star_count hs hA ho.1 sdiff_subset x hc] at h
  rw [demand,if_neg ha] at hh
  omega
end

end SpectralFactors.Flow
