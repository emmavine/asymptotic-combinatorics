module

public import SpectralFactors.Flow.Skeleton

@[expose] public section

/-! Finite slots and Hall's condition for sets of edges. -/

namespace SpectralFactors.Flow

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {J : Edges V} {U S : Finset V} {n : V → ℕ} {p : V × ℕ} {x : V}

def spotsAt (n : V → ℕ) (x : V) : Finset (V × ℕ) :=
  ({x} : Finset V) ×ˢ range (n x)

def spots (n : V → ℕ) (S : Finset V) : Finset (V × ℕ) :=
  S.biUnion (spotsAt n)

@[simp] lemma mem_spotsAt : p ∈ spotsAt n x ↔ p.1 = x ∧ p.2 < n x := by
  rw [spotsAt, mem_product, mem_singleton, mem_range]

@[simp] lemma mem_spots : p ∈ spots n S ↔ p.1 ∈ S ∧ p.2 < n p.1 := by
  simp [spots]

@[simp] lemma card_spotsAt (n : V → ℕ) (x : V) : (spotsAt n x).card = n x := by
  simp [spotsAt]

lemma card_spots (n : V → ℕ) (S : Finset V) :
    (spots n S).card = ∑ x ∈ S, n x := by
  unfold spots
  rw [card_biUnion]
  · simp
  intro x _ y _ hxy
  apply disjoint_left.mpr
  intro p h₁ h₂
  exact hxy ((mem_spotsAt.mp h₁).1.symm.trans (mem_spotsAt.mp h₂).1)

/-- The union of the slots available to a set of edges is indexed by the
vertices in their union. This works for arbitrary finite hypergraphs. -/
lemma hall_bound (hU : Carried J U)
    (hcap : ∀ S ⊆ U, (induced J S).card ≤ ∑ x ∈ S, n x) (t : Finset ↥J) :
    t.card ≤ (t.biUnion fun e => spots n e.val).card := by
  let S := t.biUnion Subtype.val
  have hs : S ⊆ U := by
    intro x hx
    obtain ⟨e,_,hxe⟩ := mem_biUnion.mp hx
    exact hU _ e.property hxe
  have ht : t.image Subtype.val ⊆ induced J S := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact mem_induced.mpr ⟨i.property, fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩⟩
  have heq : spots n S = t.biUnion (fun e => spots n e.val) := by
    unfold spots S
    rw [biUnion_biUnion]
  calc
    _ = (t.image Subtype.val).card := (card_image_of_injective t Subtype.val_injective).symm
    _ ≤ (induced J S).card := card_le_card ht
    _ ≤ ∑ x ∈ S, n x := hcap S hs
    _ = _ := by rw [← card_spots, heq]
end

end SpectralFactors.Flow
